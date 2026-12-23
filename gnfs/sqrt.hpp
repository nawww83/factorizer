#pragma once

// ---------------------------------------------------------------------------
// gnfs/sqrt.hpp — извлечение корней в GNFS.
//
// Рациональная сторона: X = f'(m) * prod p^(e_p/2) mod N — точный квадратный
// корень из prod(a - b*m), посчитанный по факторизациям соотношений.
//
// Алгебраическая сторона: prod(a - b*alpha) является квадратом в Z[alpha]
// (с точностью до единицы). Корень ищется через F_{q^d}: квадратный корень
// в конечном поле + подъём Ньютона—Гензеля в базе q до нужной точности,
// после чего коэффициенты подставляются в x = m.
//
// Код вынесен из прежней реализации (gnfs_legacy.hpp) с двумя отличиями:
//   * набор двучленов (a,b) берётся из Relation::ab (после фильтрации LP
//     строка склеена из нескольких соотношений — их и перемножаем);
//   * все помощники стали свободными функциями шаблона по типу числа.
// ---------------------------------------------------------------------------

#include "common.hpp"
#include "relation.hpp"

#include <cassert>
#include <memory>

#if defined(__GLIBC__)
#  include <malloc.h>
#endif

namespace bignum::gnfs {

using RadixQ = std::vector<u32>;

inline int legendre_symbol64(u64 a, u64 p)
{
    a %= p;
    if (a == 0)
        return 0;
    const u64 r = pow_mod64(a, (p - 1) / 2, p);
    if (r == 1)
        return 1;
    if (r == p - 1)
        return -1;
    return 0;
}

inline std::vector<u32> poly_mul_mod_q(const std::vector<u32> &A,
                                       const std::vector<u32> &B,
                                       const std::vector<u32> &f_mod, u32 q)
{
    const size_t d = f_mod.size() - 1;
    std::vector<u64> prod(2 * d - 1, 0);
    for (size_t i = 0; i < d; ++i) {
        if (A[i] == 0)
            continue;
        for (size_t j = 0; j < d; ++j)
            prod[i + j] = (prod[i + j] + 1ULL * A[i] * B[j]) % q;
    }
    for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
        const u64 lead = prod[static_cast<size_t>(i)] % q;
        if (lead == 0)
            continue;
        for (size_t j = 0; j < d; ++j) {
            const u64 sub = (lead * f_mod[j]) % q;
            prod[static_cast<size_t>(i) - d + j] =
                (prod[static_cast<size_t>(i) - d + j] + q - sub) % q;
        }
    }
    std::vector<u32> res(d);
    for (size_t i = 0; i < d; ++i)
        res[i] = static_cast<u32>(prod[i] % q);
    return res;
}

inline std::vector<u32> poly_pow_mod_q(std::vector<u32> base, u64 exp,
                                       const std::vector<u32> &f_mod, u32 q)
{
    const size_t d = f_mod.size() - 1;
    std::vector<u32> res(d, 0);
    res[0] = 1;
    while (exp > 0) {
        if (exp & 1)
            res = poly_mul_mod_q(res, base, f_mod, q);
        base = poly_mul_mod_q(base, base, f_mod, q);
        exp >>= 1;
    }
    return res;
}

inline void poly_trim_mod_q(std::vector<u32> &v)
{
    while (!v.empty() && v.back() == 0)
        v.pop_back();
}

inline u32 inv_mod_q(u32 a, u32 p)
{
    u64 t = 0, newt = 1;
    i64 r = p, newr = static_cast<i64>(a % p);
    while (newr != 0) {
        const i64 qq = r / newr;
        const i64 tmp = static_cast<i64>(t) - qq * static_cast<i64>(newt);
        t = static_cast<u64>(newt);
        newt = static_cast<u64>(tmp);
        const i64 tr = r - qq * newr;
        r = newr;
        newr = tr;
    }
    if (r != 1)
        return 0;
    if (static_cast<i64>(t) < 0)
        t += p;
    return static_cast<u32>(t);
}

inline std::vector<u32> poly_gcd_mod_q(std::vector<u32> a, std::vector<u32> b, u32 q)
{
    poly_trim_mod_q(a);
    poly_trim_mod_q(b);
    while (!b.empty()) {
        const u32 inv_lead = inv_mod_q(b.back(), q);
        std::vector<u32> r = a;
        while (!r.empty() && r.size() >= b.size()) {
            const size_t shift = r.size() - b.size();
            const u32 coef = static_cast<u32>(1ULL * r.back() * inv_lead % q);
            if (coef != 0) {
                for (size_t i = 0; i < b.size(); ++i) {
                    const u64 sub = 1ULL * b[i] * coef % q;
                    r[shift + i] = static_cast<u32>((r[shift + i] + q - sub) % q);
                }
            }
            poly_trim_mod_q(r);
        }
        a = std::move(b);
        b = std::move(r);
    }
    return a;
}

// Критерий Фробениуса: f степени d неприводим над F_q.
inline bool is_irreducible_mod_q_fast(const std::vector<u32> &f_mod, u32 q)
{
    const size_t d = f_mod.size() - 1;
    if (d < 2)
        return false;

    std::vector<size_t> need_k;
    for (size_t pp = 2; pp <= d; ++pp) {
        if (d % pp != 0)
            continue;
        bool is_prime = true;
        for (size_t t = 2; t * t <= pp; ++t)
            if (pp % t == 0) {
                is_prime = false;
                break;
            }
        if (is_prime)
            need_k.push_back(d / pp);
    }

    std::vector<u32> g(d, 0);
    g[1] = 1;
    for (size_t k = 1; k <= d; ++k) {
        g = poly_pow_mod_q(g, q, f_mod, q);
        if (k == d) {
            for (size_t i = 0; i < d; ++i) {
                const u32 want = (i == 1) ? 1u : 0u;
                if (g[i] != want)
                    return false;
            }
        } else if (std::find(need_k.begin(), need_k.end(), k) != need_k.end()) {
            std::vector<u32> diff = g;
            diff[1] = (diff[1] + q - 1) % q;
            auto gd = poly_gcd_mod_q(f_mod, diff, q);
            poly_trim_mod_q(gd);
            const bool is_one = gd.empty() || (gd.size() == 1 && gd[0] != 0);
            if (!is_one)
                return false;
        }
    }
    return true;
}

// --- арифметика с фиксированной базой q^K (уравновешенное представление) ---

inline RadixQ rq_add(const RadixQ &a, const RadixQ &b, u32 q, size_t K)
{
    RadixQ res(K, 0);
    u32 carry = 0;
    for (size_t i = 0; i < K; ++i) {
        const u32 av = (i < a.size()) ? a[i] : 0;
        const u32 bv = (i < b.size()) ? b[i] : 0;
        const u32 s = av + bv + carry;
        if (s >= q) {
            res[i] = s - q;
            carry = 1;
        } else {
            res[i] = s;
            carry = 0;
        }
    }
    return res;
}

inline RadixQ rq_sub(const RadixQ &a, const RadixQ &b, u32 q, size_t K)
{
    RadixQ res(K, 0);
    i64 borrow = 0;
    for (size_t i = 0; i < K; ++i) {
        const i64 av = (i < a.size()) ? static_cast<i64>(a[i]) : 0;
        const i64 bv = (i < b.size()) ? static_cast<i64>(b[i]) : 0;
        const i64 dif = av - bv - borrow;
        if (dif < 0) {
            res[i] = static_cast<u32>(dif + static_cast<i64>(q));
            borrow = 1;
        } else {
            res[i] = static_cast<u32>(dif);
            borrow = 0;
        }
    }
    return res;
}

// --- быстрое умножение цифр в базе q (Карацуба) ---------------------------
// Свёртка массивов цифр (каждая < q). Коэффициенты свёртки при большом K не
// влезают в u64, поэтому копим в __int128; итог переносится в базу q обычным
// переносом. Ниже порога — школьное умножение.
inline std::vector<__int128> conv_school(const u64 *a, size_t na, const u64 *b, size_t nb)
{
    std::vector<__int128> out(na + nb - 1, 0);
    for (size_t i = 0; i < na; ++i) {
        const __int128 ai = a[i];
        if (ai == 0)
            continue;
        for (size_t j = 0; j < nb; ++j)
            out[i + j] += ai * static_cast<__int128>(b[j]);
    }
    return out;
}

inline std::vector<__int128> conv_fast(const u64 *a, size_t na, const u64 *b, size_t nb)
{
    constexpr size_t kThreshold = 32;
    if (na <= kThreshold || nb <= kThreshold || std::max(na, nb) <= kThreshold * 2)
        return conv_school(a, na, b, nb);
    // Стоп на верхних уровнях рекурсии: возвращаем нули правильного размера
    // (см. комментарий в ntt_conv).
    if (stop_requested())
        return std::vector<__int128>(na + nb - 1, 0);
    const size_t m = (std::max(na, nb) + 1) / 2;
    const size_t na0 = std::min(na, m), na1 = na > m ? na - m : 0;
    const size_t nb0 = std::min(nb, m), nb1 = nb > m ? nb - m : 0;
    const auto z0 = conv_fast(a, na0, b, nb0);
    const auto z2 = conv_fast(a + m, na1, b + m, nb1);
    std::vector<u64> sa(std::max(na0, na1), 0), sb(std::max(nb0, nb1), 0);
    for (size_t i = 0; i < sa.size(); ++i)
        sa[i] = (i < na0 ? a[i] : 0) + (i < na1 ? a[m + i] : 0);
    for (size_t i = 0; i < sb.size(); ++i)
        sb[i] = (i < nb0 ? b[i] : 0) + (i < nb1 ? b[m + i] : 0);
    auto z1 = conv_fast(sa.data(), sa.size(), sb.data(), sb.size());
    for (size_t i = 0; i < z0.size(); ++i)
        z1[i] -= z0[i];
    for (size_t i = 0; i < z2.size(); ++i)
        z1[i] -= z2[i];
    std::vector<__int128> out(na + nb - 1, 0);
    for (size_t i = 0; i < z0.size(); ++i)
        out[i] += z0[i];
    for (size_t i = 0; i < z2.size() && 2 * m + i < out.size(); ++i)
        out[2 * m + i] += z2[i];
    for (size_t i = 0; i < z1.size() && m + i < out.size(); ++i)
        out[m + i] += z1[i];
    return out;
}

// --- квазилинейное умножение цифр: NTT + CRT -----------------------------
// Карацуба — K^1.585; при K в миллионы цифр (320–400 бит) нужен O(K log K).
// Свёртка цифр (каждая < q < 2^24) считается по модулю трёх NTT-простых и
// восстанавливается точным CRT в __int128: коэффициент свёртки одного
// произведения < K·q² < 2^72, а произведение простых ~2^87 (для полинома
// степени d <= 6 сумма из d таких свёрток < 2^76), так что восстановление
// однозначно. Максимум преобразования — 2^25 (его задаёт m2 = 5*2^25+1);
// длиннее — откат на Карацубу.
inline u64 ntt_mul(u64 a, u64 b, u64 p);
inline u64 ntt_pow(u64 a, u64 e, u64 p);

struct NttMod
{
    u64 p = 0;   // простое p = odd·2^v + 1
    u32 v = 0;   // v = v2(p−1)
    u64 w = 0;   // первообразный корень порядка 2^v
    u64 im = 0;  // floor(2^64 / p) для быстрого Барретта при p < 2^32
    // Предвычисленные степени корней. Для слоя len = 2*half элементы
    // w_fwd[half + j] = w_len^j и w_inv[half + j] = w_len^{-j}, 0 <= j < half.
    // Строятся по требованию до текущей длины n (а не сразу до 2^25):
    // на n = 2^20 таблицы двух массивов занимают 16 МБ на модуль.
    mutable std::vector<u32> w_fwd;
    mutable std::vector<u32> w_inv;
    mutable size_t built_n = 0;
    mutable std::mutex mtx;

    NttMod() = default;
    NttMod(const NttMod &) = delete;
    NttMod &operator=(const NttMod &) = delete;
    NttMod(NttMod &&o) noexcept : p(o.p), v(o.v), w(o.w), im(o.im) {}
    NttMod &operator=(NttMod &&o) noexcept
    {
        p = o.p;
        v = o.v;
        w = o.w;
        im = o.im;
        return *this;
    }

    bool ensure_tables(size_t n) const
    {
        if (built_n >= n)
            return true;
        std::lock_guard<std::mutex> lk(mtx);
        if (built_n >= n)
            return true;
        w_fwd.resize(n);
        w_inv.resize(n);
        for (size_t half = std::max<size_t>(1, built_n); half < n; half <<= 1) {
            if (stop_requested())
                return false;
            const size_t len = half << 1;
            const u32 k = static_cast<u32>(std::countr_zero(len));
            const u64 wl = ntt_pow(w, static_cast<u64>(1) << (v - k), p);
            const u64 iwl = ntt_pow(wl, p - 2, p);
            u64 wn = 1, iwn = 1;
            const bool fast_barr = p < (u64{1} << 32);
            auto mulp = [&](u64 a, u64 b) -> u64 {
                if (fast_barr) {
                    const u64 x = a * b;
                    const u64 q = static_cast<u64>(
                        (static_cast<unsigned __int128>(x) * im) >> 64);
                    u64 r = x - q * p;
                    if (r >= p)
                        r -= p;
                    return r;
                }
                return ntt_mul(a, b, p);
            };
            for (size_t j = 0; j < half; ++j) {
                if ((j & 0xFFF) == 0 && stop_requested())
                    return false;
                w_fwd[half + j] = static_cast<u32>(wn);
                w_inv[half + j] = static_cast<u32>(iwn);
                wn = mulp(wn, wl);
                iwn = mulp(iwn, iwl);
            }
        }
        built_n = n;
        return true;
    }
};

// Быстрое умножение по модулю для горячих циклов NTT: при p < 2^32
// произведение a*b < 2^64, а деление заменяется одним 64x64->128 умножением
// на обратную величину im = floor(2^64/p) и одним вычитанием.
inline u64 ntt_mul_b(u64 a, u64 b, u64 p, u64 im)
{
    const u64 x = a * b;
    const u64 q = static_cast<u64>((static_cast<unsigned __int128>(x) * im) >> 64);
    u64 r = x - q * p;
    if (r >= p)
        r -= p;
    return r;
}

inline u64 ntt_mul_fast(u64 a, u64 b, const NttMod &m)
{
    if (m.p < (u64{1} << 32))
        return ntt_mul_b(a, b, m.p, m.im);
    return static_cast<u64>(static_cast<unsigned __int128>(a) * b % m.p);
}

// Умножение по модулю для NTT.
//
// Модули NTT держим меньше 2^32: тогда произведение двух вычетов меньше 2^64 и
// достаточно обычного u64 (быстрее 128-битного деления). Для модулей >= 2^32
// оставлен 128-битный путь, чтобы не было тихого переполнения.
inline u64 ntt_mul(u64 a, u64 b, u64 p)
{
    if (p < (u64{1} << 32))
        return a * b % p;
    return static_cast<u64>(static_cast<unsigned __int128>(a) * b % p);
}

inline u64 ntt_pow(u64 a, u64 e, u64 p)
{
    u64 r = 1 % p;
    a %= p;
    while (e) {
        if (e & 1)
            r = ntt_mul(r, a, p);
        a = ntt_mul(a, a, p);
        e >>= 1;
    }
    return r;
}

inline NttMod make_ntt_mod(u64 p)
{
    u64 m = p - 1;
    u32 v = 0;
    while ((m & 1) == 0) {
        m >>= 1;
        ++v;
    }
    u64 g = 2;
    while (ntt_pow(g, (p - 1) / 2, p) != p - 1)
        ++g; // квадратичный невычет => порядок g делится на 2^v
    NttMod out;
    out.p = p;
    out.v = v;
    out.w = ntt_pow(g, m, p); // порядок ровно 2^v
    out.im = static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / p);
    return out;
}

// Переиспользуемая арена NTT на время compute_sqrt: пул потоков и плоские
// буферы. В отличие от static thread_local векторов память гарантированно
// освобождается при выходе из compute_sqrt (или из автономного rq_mul).
struct NttArena
{
    bl::ThreadPool pool;
    std::vector<u32> memNtt;
    std::vector<u32> mem32;
    size_t usedNtt = 0;
    size_t used32 = 0;

    // Кэш прямых NTT-образов коэффициентов f_rq для редукции в poly_mul.
    const void *cache_f_id = nullptr;
    size_t cache_K = 0;
    size_t cache_ntt_len = 0;
    size_t cache_d = 0;
    std::vector<u32> cache_fhat; // [m][j][t], упаковано по 3 модулям

    static u32 default_threads()
    {
        if (const char *s = std::getenv("GNFS_NTT_THREADS")) {
            const long v = std::strtol(s, nullptr, 10);
            if (v > 0)
                return static_cast<u32>(std::min<long>(v, 1024));
        }
        return std::max(1u, ::bignum::cpu::worker_thread_count());
    }

    explicit NttArena(u32 nthreads = 0)
        : pool(nthreads ? nthreads : default_threads())
    {
    }

    ~NttArena()
    {
        // Арена живёт только на время compute_sqrt: освобождаем большие
        // векторы и возвращаем страницы ОС (glibc иначе держит их в heap).
        const bool had_large =
            memNtt.capacity() * sizeof(u32) + mem32.capacity() * sizeof(u32)
                + cache_fhat.capacity() * sizeof(u32)
            >= (size_t{1} << 20);
        std::vector<u32>().swap(memNtt);
        std::vector<u32>().swap(mem32);
        std::vector<u32>().swap(cache_fhat);
#if defined(__GLIBC__)
        if (had_large)
            malloc_trim(0);
#endif
    }

    struct Mark
    {
        size_t mNtt;
        size_t m32;
    };
    Mark mark() const { return Mark{usedNtt, used32}; }
    void restore(Mark m)
    {
        usedNtt = m.mNtt;
        used32 = m.m32;
    }

    // Резервирует суммарный размер (в элементах) до выдачи указателей:
    // внутри одной операции takeNtt/take32 уже не перевыделяют память.
    void reserveNtt(size_t total)
    {
        if (memNtt.size() < total)
            memNtt.resize(total);
    }
    void reserve32(size_t total)
    {
        if (mem32.size() < total)
            mem32.resize(total);
    }
    u32 *takeNtt(size_t n)
    {
        u32 *p = memNtt.data() + usedNtt;
        usedNtt += n;
        return p;
    }
    u32 *take32(size_t n)
    {
        u32 *p = mem32.data() + used32;
        used32 += n;
        return p;
    }
};

// --- NTT без bit-reversal: DIF вперёд и DIT назад -------------------------
//
// Прямое преобразование (DIF, бабочка Джентельмена—Санде) идёт по слоям сверху
// вниз и оставляет результат в bit-reversed порядке. Обратное (DIT, Кули—
// Тьюки) принимает этот порядок и идёт снизу вверх, сразу возвращая
// естественный порядок. Поточечное умножение инвариантно к перестановке
// индексов, поэтому bit-reversal проходов нет вовсе.
//
// Внешние слои (len > kTile) режутся на полосы бабочек между потоками пула;
// внутренние 15 слоёв каждый поток выполняет целиком для L1/L2-тайла kTile,
// пока тайл ещё в кэше ядра.

constexpr size_t kNttTile = size_t{1} << 15; // 32768 * 8 = 256 КБ (L2)
// Меньшие преобразования выгоднее считать в одном потоке: пробуждение пула
// дороже самих бабочек.
constexpr size_t kNttParallelMin = size_t{1} << 15;

inline bool ntt_dif_block(u32 *a, size_t tile_n, const NttMod &m)
{
    const u64 p = m.p;
    const u64 im = m.im;
    const bool fast = p < (u64{1} << 32);
    const u32 *wf = m.w_fwd.data();
    for (size_t half = tile_n >> 1; half > 0; half >>= 1) {
        if (stop_requested())
            return false;
        const size_t len = half << 1;
        const u32 *w_layer = wf + half;
        for (size_t i = 0; i < tile_n; i += len) {
            u32 *blk = a + i;
            if (fast) {
                // j = 0: w^0 = 1, умножение не нужно.
                {
                    const u64 x = blk[0];
                    const u64 y = blk[half];
                    u64 sum = x + y;
                    if (sum >= p)
                        sum -= p;
                    blk[0] = static_cast<u32>(sum);
                    blk[half] = static_cast<u32>((x >= y) ? (x - y) : (x + p - y));
                }
                size_t j = 1;
                for (; j + 4 <= half; j += 4) {
                    for (size_t u = 0; u < 4; ++u) {
                        const size_t jj = j + u;
                        const u64 x = blk[jj];
                        const u64 y = blk[jj + half];
                        u64 sum = x + y;
                        if (sum >= p)
                            sum -= p;
                        const u64 diff = (x >= y) ? (x - y) : (x + p - y);
                        blk[jj] = sum;
                        blk[jj + half] = ntt_mul_b(diff, w_layer[jj], p, im);
                    }
                }
                for (; j < half; ++j) {
                    const u64 x = blk[j];
                    const u64 y = blk[j + half];
                    u64 sum = x + y;
                    if (sum >= p)
                        sum -= p;
                    const u64 diff = (x >= y) ? (x - y) : (x + p - y);
                    blk[j] = sum;
                    blk[j + half] = ntt_mul_b(diff, w_layer[j], p, im);
                }
            } else {
                for (size_t j = 0; j < half; ++j) {
                    const u64 x = blk[j];
                    const u64 y = blk[j + half];
                    u64 sum = x + y;
                    if (sum >= p)
                        sum -= p;
                    const u64 diff = (x >= y) ? (x - y) : (x + p - y);
                    blk[j] = sum;
                    blk[j + half] = ntt_mul_fast(diff, w_layer[j], m);
                }
            }
        }
    }
    return true;
}

inline bool ntt_dit_block(u32 *a, size_t tile_n, const NttMod &m)
{
    const u64 p = m.p;
    const u64 im = m.im;
    const bool fast = p < (u64{1} << 32);
    const u32 *wi = m.w_inv.data();
    for (size_t half = 1; half < tile_n; half <<= 1) {
        if (stop_requested())
            return false;
        const size_t len = half << 1;
        const u32 *w_layer = wi + half;
        for (size_t i = 0; i < tile_n; i += len) {
            u32 *blk = a + i;
            if (fast) {
                // j = 0: w^0 = 1, умножение не нужно.
                {
                    const u64 x = blk[0];
                    const u64 y = blk[half];
                    u64 sum = x + y;
                    if (sum >= p)
                        sum -= p;
                    blk[0] = static_cast<u32>(sum);
                    blk[half] = static_cast<u32>((x >= y) ? (x - y) : (x + p - y));
                }
                size_t j = 1;
                for (; j + 4 <= half; j += 4) {
                    for (size_t u = 0; u < 4; ++u) {
                        const size_t jj = j + u;
                        const u64 x = blk[jj];
                        const u64 y = ntt_mul_b(blk[jj + half], w_layer[jj], p, im);
                        u64 sum = x + y;
                        if (sum >= p)
                            sum -= p;
                        const u64 diff = (x >= y) ? (x - y) : (x + p - y);
                        blk[jj] = sum;
                        blk[jj + half] = diff;
                    }
                }
                for (; j < half; ++j) {
                    const u64 x = blk[j];
                    const u64 y = ntt_mul_b(blk[j + half], w_layer[j], p, im);
                    u64 sum = x + y;
                    if (sum >= p)
                        sum -= p;
                    const u64 diff = (x >= y) ? (x - y) : (x + p - y);
                    blk[j] = sum;
                    blk[j + half] = diff;
                }
            } else {
                for (size_t j = 0; j < half; ++j) {
                    const u64 x = blk[j];
                    const u64 y = ntt_mul_fast(blk[j + half], w_layer[j], m);
                    u64 sum = x + y;
                    if (sum >= p)
                        sum -= p;
                    const u64 diff = (x >= y) ? (x - y) : (x + p - y);
                    blk[j] = sum;
                    blk[j + half] = diff;
                }
            }
        }
    }
    return true;
}

inline bool ntt_parallel_ptr(u32 *data, size_t n, const NttMod &m, bool invert,
                             bl::ThreadPool *pool)
{
    if (n <= 1)
        return true;
    if (stop_requested())
        return false;
    if (!m.ensure_tables(n))
        return false;
    const u64 p = m.p;
    const u64 im = m.im;
    const u32 nt =
        (pool && pool->size() > 1 && n >= kNttParallelMin) ? pool->size() : 1;

    // Тайл не больше kTile; если тайлов меньше, чем потоков, дробим тайл,
    // чтобы загрузить все ядра (математически разбиение на любые степени
    // двойки <= kTile эквивалентно).
    size_t tile_n = std::min(n, kNttTile);
    while (tile_n > 1024 && n / tile_n < nt)
        tile_n >>= 1;
    const size_t num_tiles = n / tile_n;

    auto run_tiles = [&](bool inv) -> bool {
        auto do_range = [&](size_t t_lo, size_t t_hi) {
            for (size_t ti = t_lo; ti < t_hi; ++ti) {
                if (stop_requested())
                    return;
                u32 *tile = data + ti * tile_n;
                if (inv)
                    ntt_dit_block(tile, tile_n, m);
                else
                    ntt_dif_block(tile, tile_n, m);
            }
        };
        if (nt > 1 && num_tiles > 1) {
            pool->run([&](u32 t) {
                do_range(num_tiles * t / nt, num_tiles * (t + 1) / nt);
            });
        } else {
            do_range(0, num_tiles);
        }
        return !stop_requested();
    };

    // Внешний слой DIF/DIT: полоса бабочек режется между потоками без
    // привязки к границам блоков (иначе верхний слой len=n шёл бы в 1 поток).
    auto run_outer_layer = [&](size_t half, bool inv) -> bool {
        const size_t len = half << 1;
        const size_t total = n >> 1;
        const u32 *w_layer = (inv ? m.w_inv.data() : m.w_fwd.data()) + half;
        auto job = [&](u32 t) {
            const size_t lo = total * t / nt;
            const size_t hi = total * (t + 1) / nt;
            if (lo >= hi)
                return;
            size_t b = lo / half;
            size_t j = lo % half;
            size_t pos = lo;
            while (pos < hi) {
                if (stop_requested())
                    return;
                const size_t take = std::min(half - j, hi - pos);
                u32 *blk = data + b * len;
                if (!inv) {
                    for (size_t q = 0; q < take; ++q) {
                        const size_t jj = j + q;
                        const u64 u = blk[jj];
                        const u64 v = blk[jj + half];
                        u64 sum = u + v;
                        if (sum >= p)
                            sum -= p;
                        const u64 diff = (u >= v) ? (u - v) : (u + p - v);
                        blk[jj] = sum;
                        blk[jj + half] = ntt_mul_b(diff, w_layer[jj], p, im);
                    }
                } else {
                    for (size_t q = 0; q < take; ++q) {
                        const size_t jj = j + q;
                        const u64 u = blk[jj];
                        const u64 v = ntt_mul_b(blk[jj + half], w_layer[jj], p, im);
                        u64 sum = u + v;
                        if (sum >= p)
                            sum -= p;
                        const u64 diff = (u >= v) ? (u - v) : (u + p - v);
                        blk[jj] = sum;
                        blk[jj + half] = diff;
                    }
                }
                pos += take;
                ++b;
                j = 0;
            }
        };
        if (nt > 1)
            pool->run(job);
        else
            job(0);
        return !stop_requested();
    };

    if (!invert) {
        for (size_t half = n >> 1; half >= tile_n; half >>= 1) {
            if (!run_outer_layer(half, false))
                return false;
            if (half == tile_n)
                break; // защита от underflow при следующем >>= 1
        }
        if (!run_tiles(false))
            return false;
    } else {
        if (!run_tiles(true))
            return false;
        for (size_t half = tile_n; half < n; half <<= 1) {
            if (!run_outer_layer(half, true))
                return false;
        }
        if (stop_requested())
            return false;
        const u64 inv_n = ntt_pow(n % p, p - 2, p);
        auto scale_job = [&](u32 t) {
            const size_t lo = n * t / nt;
            const size_t hi = n * (t + 1) / nt;
            if ((lo & 0xFFF) == 0 && stop_requested())
                return;
            for (size_t i = lo; i < hi; ++i) {
                if ((i & 0xFFFFF) == 0 && stop_requested())
                    return;
                data[i] = ntt_mul_b(data[i], inv_n, p, im);
            }
        };
        if (nt > 1)
            pool->run(scale_job);
        else
            scale_job(0);
        if (stop_requested())
            return false;
    }
    return true;
}

inline bool ntt_parallel(std::vector<u64> &a, const NttMod &m, bool invert,
                         bl::ThreadPool *pool)
{
    std::vector<u32> tmp(a.size());
    for (size_t i = 0; i < a.size(); ++i)
        tmp[i] = static_cast<u32>(a[i]);
    const bool ok = ntt_parallel_ptr(tmp.data(), tmp.size(), m, invert, pool);
    for (size_t i = 0; i < a.size(); ++i)
        a[i] = tmp[i];
    return ok;
}

// Прямая/обратная свёртка по модулю m: результат остаётся в fa[0..need-1].
inline bool ntt_conv_compute(const u64 *a, size_t na, const u64 *b, size_t nb,
                             const NttMod &m, size_t n, bl::ThreadPool *pool,
                             u32 *fa, u32 *fb)
{
    const size_t need = na + nb - 1;
    if (stop_requested())
        return false;
    std::fill_n(fa, n, static_cast<u32>(0));
    std::fill_n(fb, n, static_cast<u32>(0));
    const u64 p = m.p;
    for (size_t i = 0; i < na; ++i)
        fa[i] = static_cast<u32>(a[i] % p);
    for (size_t i = 0; i < nb; ++i)
        fb[i] = static_cast<u32>(b[i] % p);
    if (!ntt_parallel_ptr(fa, n, m, false, pool))
        return false;
    if (!ntt_parallel_ptr(fb, n, m, false, pool))
        return false;
    const u32 nt =
        (pool && pool->size() > 1 && n >= kNttParallelMin) ? pool->size() : 1;
    auto mul_job = [&](u32 t) {
        const size_t lo = n * t / nt;
        const size_t hi = n * (t + 1) / nt;
        for (size_t i = lo; i < hi; ++i) {
            if ((i & 0xFFFFF) == 0 && stop_requested())
                return;
            fa[i] = static_cast<u32>(ntt_mul_b(fa[i], fb[i], p, m.im));
        }
    };
    if (nt > 1)
        pool->run(mul_job);
    else
        mul_job(0);
    if (stop_requested())
        return false;
    if (!ntt_parallel_ptr(fa, n, m, true, pool))
        return false;
    return !stop_requested();
}

// Порог перехода на NTT (общий для rq_mul и poly_mul_radix_q).
inline size_t ntt_threshold()
{
    static const size_t k_ntt_min = [] {
        if (const char *s = std::getenv("GNFS_NTT_MIN"))
            return static_cast<size_t>(std::strtoull(s, nullptr, 10));
        return size_t{32768};
    }();
    return k_ntt_min;
}

inline size_t ntt_next_pow2(size_t need)
{
    size_t n = 1;
    while (n < need)
        n <<= 1;
    return n;
}

// Порог частотного произведения полиномов в poly_mul/poly_pseudo: там
// считается не одно rq_mul, а d^2 произведений коэффициентов пачкой, поэтому
// NTT-область выгодна уже на меньших длинах. GNFS_NTT_MIN (если задан)
// по-прежнему управляет обоими порогами; GNFS_POLY_NTT_MIN переопределяет
// только этот.
inline size_t poly_ntt_threshold()
{
    static const size_t v = [] {
        if (const char *s = std::getenv("GNFS_POLY_NTT_MIN"))
            return static_cast<size_t>(std::strtoull(s, nullptr, 10));
        if (std::getenv("GNFS_NTT_MIN"))
            return ntt_threshold();
        return size_t{512};
    }();
    return v;
}

inline void ntt(std::vector<u64> &a, const NttMod &m, bool invert)
{
    std::vector<u32> tmp(a.size());
    for (size_t i = 0; i < a.size(); ++i)
        tmp[i] = static_cast<u32>(a[i]);
    ntt_parallel_ptr(tmp.data(), tmp.size(), m, invert, nullptr);
    for (size_t i = 0; i < a.size(); ++i)
        a[i] = tmp[i];
}

inline std::vector<u64> ntt_conv(const u64 *a, size_t na, const u64 *b, size_t nb,
                                 const NttMod &m, NttArena *arena = nullptr)
{
    const size_t need = na + nb - 1;
    if (stop_requested())
        return std::vector<u64>(need, 0);
    const size_t n = ntt_next_pow2(need);
    std::optional<NttArena> local;
    if (!arena) {
        local.emplace();
        arena = &*local;
    }
    NttArena &ar = *arena;
    const NttArena::Mark mk = ar.mark();
    struct Guard
    {
        NttArena &a;
        NttArena::Mark m;
        ~Guard() { a.restore(m); }
    } guard{ar, mk};
    ar.reserveNtt(ar.usedNtt + 2 * n);
    u32 *fa = ar.takeNtt(n);
    u32 *fb = ar.takeNtt(n);
    if (!ntt_conv_compute(a, na, b, nb, m, n, &ar.pool, fa, fb))
        return std::vector<u64>(need, 0);
    std::vector<u64> out(need);
    for (size_t i = 0; i < need; ++i)
        out[i] = fa[i];
    return out;
}

inline const NttMod &ntt_mod1()
{
    static const NttMod m = make_ntt_mod(469762049); // 7*2^26+1
    return m;
}

inline const NttMod &ntt_mod2()
{
    static const NttMod m = make_ntt_mod(167772161); // 5*2^25+1
    return m;
}

inline const NttMod &ntt_mod3()
{
    // 2281701377 = 17*2^27+1: предел conv_ntt задаёт m2 (2^25), т.е. K до
    // 16M цифр. Произведение трёх модулей ~2^87 больше коэффициента свёртки.
    static const NttMod m = make_ntt_mod(2281701377);
    return m;
}

struct NttCrtConst
{
    u64 inv_p1_mod_p2;
    u64 inv_p1p2_mod_p3;
    __int128 p1;
    __int128 p1p2;

    NttCrtConst()
    {
        const NttMod &m1 = ntt_mod1();
        const NttMod &m2 = ntt_mod2();
        const NttMod &m3 = ntt_mod3();
        inv_p1_mod_p2 = ntt_pow(m1.p % m2.p, m2.p - 2, m2.p);
        const u64 p1p2_mod_p3 = (m1.p % m3.p) * (m2.p % m3.p) % m3.p;
        inv_p1p2_mod_p3 = ntt_pow(p1p2_mod_p3, m3.p - 2, m3.p);
        p1 = m1.p;
        p1p2 = (__int128)m1.p * m2.p;
    }

    // Точное восстановление по вычетам r1 (m1), r2 (m2), r3 (m3).
    inline __int128 restore(u64 r1, u64 r2, u64 r3) const
    {
        const NttMod &m2 = ntt_mod2();
        const NttMod &m3 = ntt_mod3();
        u64 d2 = r2 + m2.p - (r1 % m2.p);
        if (d2 >= m2.p)
            d2 -= m2.p;
        const u64 t2 = d2 * inv_p1_mod_p2 % m2.p;
        const __int128 c12 = p1 * t2 + r1;
        const u64 c12_mod_p3 = static_cast<u64>(c12 % m3.p);
        u64 d3 = r3 + m3.p - c12_mod_p3;
        if (d3 >= m3.p)
            d3 -= m3.p;
        const u64 t3 = d3 * inv_p1p2_mod_p3 % m3.p;
        return c12 + p1p2 * t3;
    }
};

inline const NttCrtConst &ntt_crt_const()
{
    static const NttCrtConst c;
    return c;
}

// Деление 128-битного переноса на u32-основание q (q < 2^24 в GNFS):
// вместо медленного __divti3 три шага деления 64-битного числа на q по
// Барретту (invq = floor(2^64/q)). Для cur < 2^96 это точный частный случай;
// выше — запасной обычный путь.
inline void ntt_divmod_q(unsigned __int128 cur, u32 q, u64 invq, u32 &rem,
                         unsigned __int128 &quot)
{
    if ((cur >> 96) != 0) {
        quot = cur / q;
        rem = static_cast<u32>(cur - quot * q);
        return;
    }
    const auto step = [&](u64 limb, u64 &qd, u64 &rr) {
        const u64 acc = (rr << 32) | limb;
        u64 est = static_cast<u64>((static_cast<unsigned __int128>(acc) * invq) >> 64);
        u64 r = acc - est * q;
        if (r >= q) {
            r -= q;
            ++est;
        }
        qd = est;
        rr = r;
    };
    u64 rr = 0, q0, q1, q2;
    step(static_cast<u64>(static_cast<u32>(cur >> 64)), q2, rr);
    step(static_cast<u64>(static_cast<u32>(cur >> 32)), q1, rr);
    step(static_cast<u64>(static_cast<u32>(cur)), q0, rr);
    rem = static_cast<u32>(rr);
    quot = (static_cast<unsigned __int128>(q2) << 64)
           | (static_cast<u64>(q1) << 32) | q0;
}

// Деление u64 на u32-основание q по Барретту (invq = floor(2^64/q)).
inline u64 ntt_divmod_u64(u64 cur, u32 q, u64 invq, u32 &rem)
{
    u64 qd = static_cast<u64>((static_cast<unsigned __int128>(cur) * invq) >> 64);
    u64 r = cur - qd * q;
    if (r >= q) {
        r -= q;
        ++qd;
    }
    rem = static_cast<u32>(r);
    return qd;
}

inline std::vector<__int128> conv_ntt(const u64 *a, size_t na, const u64 *b, size_t nb,
                                      NttArena *arena = nullptr)
{
    const NttMod &m1 = ntt_mod1();
    const NttMod &m2 = ntt_mod2();
    const NttMod &m3 = ntt_mod3();
    const size_t need = na + nb - 1;
    if (stop_requested())
        return std::vector<__int128>(need, 0);
    size_t n = 1;
    while (n < need)
        n <<= 1;

    std::optional<NttArena> local;
    if (!arena) {
        local.emplace();
        arena = &*local;
    }
    NttArena &ar = *arena;
    NttArena::Mark mk = ar.mark();
    struct Guard
    {
        NttArena &a;
        NttArena::Mark m;
        ~Guard() { a.restore(m); }
    } guard{ar, mk};

    ar.reserveNtt(ar.usedNtt + 2 * n);
    ar.reserve32(ar.used32 + 2 * need);
    u32 *fa = ar.takeNtt(n);
    u32 *fb = ar.takeNtt(n);
    u32 *r1 = ar.take32(need);
    u32 *r2 = ar.take32(need);

    if (!ntt_conv_compute(a, na, b, nb, m1, n, &ar.pool, fa, fb))
        return std::vector<__int128>(need, 0);
    for (size_t i = 0; i < need; ++i)
        r1[i] = fa[i];
    if (stop_requested())
        return std::vector<__int128>(need, 0);

    if (!ntt_conv_compute(a, na, b, nb, m2, n, &ar.pool, fa, fb))
        return std::vector<__int128>(need, 0);
    for (size_t i = 0; i < need; ++i)
        r2[i] = fa[i];
    if (stop_requested())
        return std::vector<__int128>(need, 0);

    if (!ntt_conv_compute(a, na, b, nb, m3, n, &ar.pool, fa, fb))
        return std::vector<__int128>(need, 0);

    // CRT (Гарнер) в точное __int128; произведение простых ~2^87 > максимума
    // коэффициента свёртки. Восстановление идёт полосами между потоками.
    const NttCrtConst &crt = ntt_crt_const();
    std::vector<__int128> out(need);
    const u32 nt = (ar.pool.size() > 1 && need >= kNttParallelMin) ? ar.pool.size() : 1;
    auto crt_job = [&](u32 t) {
        const size_t lo = need * t / nt;
        const size_t hi = need * (t + 1) / nt;
        for (size_t i = lo; i < hi; ++i) {
            if ((i & 0xFFFFF) == 0 && stop_requested())
                return;
            out[i] = crt.restore(r1[i], r2[i], fa[i]);
        }
    };
    if (nt > 1)
        ar.pool.run(crt_job);
    else
        crt_job(0);
    if (stop_requested())
        return std::vector<__int128>(need, 0);
    return out;
}

inline RadixQ rq_mul(const RadixQ &a, const RadixQ &b, u32 q, size_t K,
                     NttArena *arena = nullptr)
{
    // Свёртка цифр: ниже порога — школьно, выше — Карацуба (см. conv_fast).
    size_t a_len = std::min(a.size(), K);
    size_t b_len = std::min(b.size(), K);
    while (a_len > 0 && a[a_len - 1] == 0)
        --a_len;
    while (b_len > 0 && b[b_len - 1] == 0)
        --b_len;
    RadixQ res(K, 0);
    if (a_len == 0 || b_len == 0)
        return res;
    if (a_len <= 128 || b_len <= 128) {
        std::vector<u64> acc(K, 0);
        for (size_t i = 0; i < a_len; ++i) {
            if (stop_requested())
                return res;
            const u64 ai = a[i];
            if (ai == 0)
                continue;
            const size_t max_j = std::min(b_len, K - i);
            for (size_t j = 0; j < max_j; ++j)
                acc[i + j] += ai * b[j];
        }
        u64 carry = 0;
        const u64 invq = static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);
        for (size_t i = 0; i < K; ++i) {
            u32 rem = 0;
            carry = ntt_divmod_u64(acc[i] + carry, q, invq, rem);
            res[i] = rem;
        }
        return res;
    }
    std::vector<u64> av(a_len), bv(b_len);
    for (size_t i = 0; i < a_len; ++i)
        av[i] = a[i];
    for (size_t i = 0; i < b_len; ++i)
        bv[i] = b[i];
    const size_t need = a_len + b_len - 1;
    const size_t ntt_len = ntt_next_pow2(need);
    // NTT выгоднее Карацубы уже с K ~ 33k (после предвычисления корней,
    // DIF/DIT без bit-reversal, L2-тайлов и параллельного CRT). Порог можно
    // переопределить через GNFS_NTT_MIN (для проверки/замеров).
    // Предел длины NTT задан наименьшей 2-адичностью из трёх модулей
    // (m2 = 5*2^25+1), поэтому 2^25: K до 16M цифр.
    const bool use_ntt = need > ntt_threshold() && ntt_len <= (size_t{1} << 25);
    const std::vector<__int128> conv =
        use_ntt ? conv_ntt(av.data(), a_len, bv.data(), b_len, arena)
                : conv_fast(av.data(), a_len, bv.data(), b_len);
    if (stop_requested())
        return res;
    unsigned __int128 carry = 0;
    const u64 invq = static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);
    for (size_t i = 0; i < K; ++i) {
        if ((i & 0xFFF) == 0 && stop_requested())
            return res;
        const unsigned __int128 cur =
            carry + (i < conv.size() ? static_cast<unsigned __int128>(conv[i]) : 0);
        u32 digit = 0;
        ntt_divmod_q(cur, q, invq, digit, carry);
        res[i] = digit;
    }
    return res;
}

template <typename T>
inline RadixQ rq_from_T(T val, u32 q, size_t K)
{
    RadixQ res(K, 0);
    for (size_t i = 0; i < K && !val.is_zero(); ++i) {
        res[i] = ::bignum::ops::rem_u32(val, q);
        val = ::bignum::ops::div_by_u32(val, q);
    }
    return res;
}

inline RadixQ rq_from_signed(i64 val, u32 q, size_t K)
{
    const bool neg = (val < 0);
    u64 abs_v = static_cast<u64>(neg ? -val : val);
    RadixQ pos(K, 0);
    for (size_t i = 0; i < K && abs_v > 0; ++i) {
        pos[i] = static_cast<u32>(abs_v % q);
        abs_v /= q;
    }
    if (!neg)
        return pos;
    return rq_sub(RadixQ(K, 0), pos, q, K);
}

inline RadixQ rq_extend_sign(RadixQ v, size_t k_out, u32 q)
{
    if (v.size() < k_out) {
        const u32 fill = (!v.empty() && v.back() > q / 2) ? q - 1 : 0;
        v.resize(k_out, fill);
    }
    return v;
}

// Умножение цифрового числа на скаляр c < q (с переносом).
inline RadixQ rq_mul_scalar(const RadixQ &a, u32 c, u32 q, size_t K)
{
    RadixQ r(K, 0);
    u64 carry = 0;
    const u64 invq = static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);
    for (size_t i = 0; i < K; ++i) {
        const u64 t = (i < a.size() ? static_cast<u64>(a[i]) * c : 0) + carry;
        u32 rem = 0;
        carry = ntt_divmod_u64(t, q, invq, rem);
        r[i] = rem;
    }
    return r;
}

// Проверка, что cd*row - lead*small помещается в знаковый i64 на цифру.
inline bool rq_scale_sub_small_safe(u32 cd, u32 q, size_t small_len)
{
    if (small_len == 0 || small_len > 128)
        return false;
    const unsigned __int128 q1 = q > 0 ? q - 1 : 0;
    const unsigned __int128 bound =
        2 * (static_cast<unsigned __int128>(cd) * q1
             + static_cast<unsigned __int128>(small_len) * q1 * q1 + 64);
    return bound < (static_cast<unsigned __int128>(1) << 62);
}

// Сразу row <- (cd*row - lead*small) mod q^K за один проход по цифрам:
// свёртка lead*small вычисляется на лету (small короткий, <=128 цифр),
// знаковый перенос делится по Барретту. Заменяет rq_mul_scalar + rq_mul +
// rq_sub в псевдоредукции, не создавая промежуточных RadixQ.
inline void rq_scale_sub_small(RadixQ &row, const RadixQ &lead,
                               const RadixQ &small, size_t small_len, u32 cd,
                               u32 q, size_t K, bool small_neg = false)
{
    const u64 invq = static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);
    const size_t nrow = std::min(row.size(), K);
    const size_t nlead = std::min(lead.size(), K);
    i64 carry = 0;
    for (size_t s = 0; s < K; ++s) {
        if ((s & 0xFFFF) == 0 && stop_requested())
            return;
        i64 cur = carry + (s < nrow ? static_cast<i64>(cd) * row[s] : 0);
        const size_t m_lo = s >= nlead ? s - nlead + 1 : 0;
        const size_t m_hi = std::min(s, small_len - 1);
        for (size_t m = m_lo; m <= m_hi; ++m) {
            const i64 v = static_cast<i64>(lead[s - m]) * small[m];
            if (small_neg)
                cur += v;
            else
                cur -= v;
        }
        u32 rem = 0;
        i64 quot = 0;
        if (cur >= 0) {
            const u64 qd = ntt_divmod_u64(static_cast<u64>(cur), q, invq, rem);
            quot = static_cast<i64>(qd);
        } else {
            const u64 mag = static_cast<u64>(-cur);
            u32 r = 0;
            const u64 qd = ntt_divmod_u64(mag, q, invq, r);
            if (r == 0) {
                rem = 0;
                quot = -static_cast<i64>(qd);
            } else {
                rem = q - r;
                quot = -static_cast<i64>(qd + 1);
            }
        }
        row[s] = rem;
        carry = quot;
    }
}

// Возведение скаляра в степень по модулю q^K (двоичное): нужно для множителя
// c_d^{2L}, который убирает знаменатели у корня при неунитарном f.
inline RadixQ rq_pow_scalar(u32 a, size_t e, u32 q, size_t K,
                            NttArena *arena = nullptr)
{
    // a может быть больше q (например, c_d > 2^24 при q около 2^24):
    // представляем скаляр полностью в базе q, иначе старшие цифры c_d
    // теряются и масштаб c_d^{2L} в подъёме корня считается неверно.
    RadixQ base(K, 0);
    u64 av = static_cast<u64>(a);
    for (size_t i = 0; i < K && av > 0; ++i) {
        base[i] = static_cast<u32>(av % q);
        av /= q;
    }
    RadixQ res(K, 0);
    res[0] = 1 % q;
    while (e > 0) {
        if (e & 1u)
            res = rq_mul(res, base, q, K, arena);
        e >>= 1;
        if (e > 0)
            base = rq_mul(base, base, q, K, arena);
    }
    return res;
}

// Показатель L, на который надо домножить ОБЕ стороны (X и корень),
// чтобы корень стал целым в базисе 1, alpha, ..., alpha^{d-1}.
//
// Для неунитарного f = c_d x^d + ... кольцо Z[alpha] не порядок, и
// beta = c_d*alpha — уже целое алгебраическое (Z[beta] — порядок в K).
// Элемент eta = sqrt(g'(beta)^2 * prod(c_d a_i - b_i beta)) лежит в Z[beta],
// где g(y) = c_d^{d-1} f(y/c_d) — унитарный минимальный полином beta.
// Пересчёт даёт g'(beta) = c_d^{d-2} f'(alpha) и произведение
// prod(c_d a_i - b_i beta) = c_d^{P} prod(a_i - b_i alpha) (P — число пар),
// поэтому gamma = sqrt(f'(alpha)^2 prod(a_i - b_i alpha)) связан с eta как
//   eta = c_d^{d-2+P/2} * gamma,
// то есть c_d^L * gamma лежит в Z[beta] ⊂ Z[alpha] при L >= P/2+d-2.
// P чётно (столбец lc_parity в матрице), берём L = k+d-1, k = P/2.
inline size_t lc_scale_exp(size_t pairs, size_t d)
{
    return (pairs + 1) / 2 + d - 1;
}

// Обратный к скаляру a по модулю q^K: x = a^{-1} (mod q^K). Нужен, чтобы
// привести неунитарный полином к моническому виду (см. compute_sqrt).
// Вместо ньютоновских умножений плотных чисел делим 1 + t*q^K на a в базе q:
// t выбирается из a | (1 + t*q^K) (a взаимно просто с q), после чего деление
// на маленькое a идёт одним проходом O(K).
inline RadixQ rq_inv_scalar(u32 a, u32 q, size_t K, NttArena *arena = nullptr)
{
    (void)arena;
    RadixQ x(K, 0);
    if (K == 0 || a == 0)
        return x;
    if (a == 1) {
        x[0] = 1 % q;
        return x;
    }
    const u64 qmod = q % a;
    const u64 qpow = pow_mod64(qmod, K, a);
    const u64 invqp = inv_mod64(qpow, a);
    const u64 t = (a - invqp) % a;
    u64 rem = t;
    for (size_t pos = K - 1; pos >= 1; --pos) {
        const u64 cur = rem * q;
        x[pos] = static_cast<u32>(cur / a);
        rem = cur % a;
    }
    const u64 cur0 = rem * q + 1;
    x[0] = static_cast<u32>(cur0 / a);
    return x;
}

// Частотное произведение полиномов A и B степени < d: P_k = sum_{i+j=k}
// A_i*B_j, k=0..2d-2, с обратным NTT и CRT/переносом в базу q до длины K.
// Пишет R = 2d-1 строк P (по K цифр) в переданный буфер; арена временных
// буферов сохраняется до выхода. Возвращает false только при остановке.
inline bool poly_ntt_product_into(const std::vector<RadixQ> &A,
                                  const std::vector<RadixQ> &B, u32 q, size_t K,
                                  size_t d, size_t max_a, size_t max_b,
                                  size_t ntt_len_prod, NttArena &ar, u32 *P)
{
    const NttMod *mods[3] = {&ntt_mod1(), &ntt_mod2(), &ntt_mod3()};
    const NttCrtConst &crt = ntt_crt_const();
    const size_t R = 2 * d - 1;
    const bool square = (&A == &B);
    const size_t n_trans = square ? d : 2 * d;
    const size_t need_prod = max_a + max_b - 1;
    const size_t res_len = std::min(K, need_prod);

    const NttArena::Mark prod_mk = ar.mark();
    struct ProdGuard
    {
        NttArena &a;
        NttArena::Mark m;
        ~ProdGuard() { a.restore(m); }
    } pguard{ar, prod_mk};

    const size_t stride = ntt_len_prod;
    ar.reserveNtt(ar.usedNtt + (n_trans + 1) * stride + R * K);
    u32 *trans = ar.takeNtt(n_trans * stride);
    u32 *tmp = ar.takeNtt(stride);
    u32 *scratch = ar.takeNtt(R * K);
    auto Ahat = [&](size_t i) -> u32 * { return trans + i * stride; };
    auto Bhat = [&](size_t j) -> u32 * {
        return square ? trans + j * stride : trans + (d + j) * stride;
    };
    const u32 nt =
        (ar.pool.size() > 1 && stride >= kNttParallelMin) ? ar.pool.size() : 1;

    for (int mi = 0; mi < 3; ++mi) {
        const NttMod &mod = *mods[mi];
        const u64 p = mod.p;
        const u64 im = mod.im;
        for (size_t i = 0; i < d; ++i) {
            if (stop_requested())
                return false;
            u32 *row = Ahat(i);
            std::fill_n(row, stride, static_cast<u32>(0));
            const size_t lim =
                i < A.size() ? std::min({A[i].size(), K, max_a}) : 0;
            for (size_t t = 0; t < lim; ++t)
                row[t] = A[i][t]; // q < mod.p, цифры уже < p
            if (!ntt_parallel_ptr(row, stride, mod, false, &ar.pool))
                return false;
        }
        if (!square) {
            for (size_t j = 0; j < d; ++j) {
                if (stop_requested())
                    return false;
                u32 *row = Bhat(j);
                std::fill_n(row, stride, static_cast<u32>(0));
                const size_t lim =
                    j < B.size() ? std::min({B[j].size(), K, max_b}) : 0;
                for (size_t t = 0; t < lim; ++t)
                    row[t] = B[j][t];
                if (!ntt_parallel_ptr(row, stride, mod, false, &ar.pool))
                    return false;
            }
        }
        for (size_t k = 0; k < R; ++k) {
            if (stop_requested())
                return false;
            const int i_lo = std::max<int>(0, static_cast<int>(k) - static_cast<int>(d - 1));
            const int i_hi = std::min<int>(static_cast<int>(d - 1), static_cast<int>(k));
            auto sum_job = [&](u32 tid) {
                const size_t lo = stride * tid / nt;
                const size_t hi = stride * (tid + 1) / nt;
                for (size_t t = lo; t < hi; ++t) {
                    if ((t & 0x3FFFF) == 0 && stop_requested())
                        return;
                    u64 acc = 0;
                    for (int ii = i_lo; ii <= i_hi; ++ii) {
                        const size_t i = static_cast<size_t>(ii);
                        const size_t j = k - i;
                        const u64 prod = ntt_mul_b(Ahat(i)[t], Bhat(j)[t], p, im);
                        acc += prod;
                        if (acc >= p)
                            acc -= p;
                    }
                    tmp[t] = static_cast<u32>(acc);
                }
            };
            if (nt > 1)
                ar.pool.run(sum_job);
            else
                sum_job(0);
            if (stop_requested())
                return false;
            if (!ntt_parallel_ptr(tmp, stride, mod, true, &ar.pool))
                return false;
            if (mi < 2) {
                u32 *dst = (mi == 0 ? P : scratch) + k * K;
                for (size_t t = 0; t < res_len; ++t)
                    dst[t] = static_cast<u32>(tmp[t]);
            } else {
                u32 *dst = P + k * K;
                u32 *r2row = scratch + k * K;
                unsigned __int128 carry = 0;
                const u64 invq =
                    static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);
                for (size_t t = 0; t < K; ++t) {
                    if ((t & 0xFFFF) == 0 && stop_requested())
                        return false;
                    unsigned __int128 cur = carry;
                    if (t < res_len) {
                        const u64 r1 = dst[t];
                        const u64 r2 = r2row[t];
                        cur += static_cast<unsigned __int128>(crt.restore(r1, r2, tmp[t]));
                    }
                    u32 digit = 0;
                    ntt_divmod_q(cur, q, invq, digit, carry);
                    dst[t] = digit;
                }
            }
        }
    }
    return true;
}

// Обратный к RadixQ-элементу a по модулю q^K (a[0] взаимно просто с q):
// ньютоновское удвоение x <- x*(2 - a*x). Нужен, когда показатель степени
// при неунитарном f отрицателен: сначала возводим малый c_d в степень
// (числа по пути короткие), затем обращаем результат, не гоняя плотный
// K-значный обратный по всем битам показателя.
inline RadixQ rq_inv_radix(const RadixQ &a, u32 q, size_t K, NttArena *arena = nullptr)
{
    RadixQ x(1, static_cast<u32>(inv_mod64(a[0] % q, q)));
    size_t cur = 1;
    while (cur < K) {
        if (stop_requested())
            return RadixQ(K, 0);
        const size_t nk = std::min(cur * 2, K);
        x.resize(nk, 0);
        const RadixQ ax = rq_mul(a, x, q, nk, arena);
        RadixQ two(nk, 0);
        two[0] = 2;
        const RadixQ t = rq_sub(two, ax, q, nk);
        x = rq_mul(x, t, q, nk, arena);
        cur = nk;
    }
    return x;
}

inline std::vector<RadixQ> poly_mul_radix_q(const std::vector<RadixQ> &A,
                                            const std::vector<RadixQ> &B,
                                            const std::vector<RadixQ> &f_rq, u32 q, size_t K,
                                            size_t d, NttArena *arena = nullptr)
{
    auto zero_result = [&]() { return std::vector<RadixQ>(d, RadixQ(K, 0)); };
    auto trim_len = [&](const RadixQ &v, size_t lim) -> size_t {
        size_t n = std::min(v.size(), lim);
        while (n > 0 && v[n - 1] == 0)
            --n;
        return n;
    };

    size_t max_a = 0, max_b = 0, max_f = 0;
    for (size_t i = 0; i < d && i < A.size(); ++i)
        max_a = std::max(max_a, trim_len(A[i], K));
    for (size_t j = 0; j < d && j < B.size(); ++j)
        max_b = std::max(max_b, trim_len(B[j], K));
    std::vector<size_t> f_lens(d, 0);
    for (size_t j = 0; j < d && j < f_rq.size(); ++j) {
        f_lens[j] = trim_len(f_rq[j], K);
        max_f = std::max(max_f, f_lens[j]);
    }
    if (max_a == 0 || max_b == 0)
        return zero_result();

    const size_t need_prod = max_a + max_b - 1;
    const size_t ntt_len_prod = ntt_next_pow2(need_prod);
    const size_t need_red = max_f > 0 ? K + max_f - 1 : 0;
    const size_t ntt_len_red = max_f > 0 ? ntt_next_pow2(need_red) : 0;
    constexpr size_t kNttMaxLen = size_t{1} << 25;
    const bool use_ntt = K > poly_ntt_threshold() && q < ntt_mod2().p
                         && ntt_len_prod <= kNttMaxLen
                         && (max_f == 0 || ntt_len_red <= kNttMaxLen);

    if (!use_ntt) {
        std::vector<RadixQ> prod(2 * d - 1, RadixQ(K, 0));
        for (size_t i = 0; i < d; ++i) {
            if (stop_requested())
                break; // значения не нужны: lift_root сразу вернёт отказ
            for (size_t j = 0; j < d; ++j) {
                const RadixQ term = rq_mul(A[i], B[j], q, K, arena);
                prod[i + j] = rq_add(prod[i + j], term, q, K);
            }
        }
        for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
            if (stop_requested())
                break;
            const RadixQ &lead = prod[static_cast<size_t>(i)];
            for (size_t j = 0; j < d; ++j) {
                const RadixQ sub = rq_mul(lead, f_rq[j], q, K, arena);
                prod[static_cast<size_t>(i) - d + j] =
                    rq_sub(prod[static_cast<size_t>(i) - d + j], sub, q, K);
            }
        }
        prod.resize(d);
        return prod;
    }

    std::optional<NttArena> local_arena;
    if (!arena) {
        local_arena.emplace();
        arena = &*local_arena;
    }
    NttArena &ar = *arena;
    const NttArena::Mark base_mk = ar.mark();
    struct Guard
    {
        NttArena &a;
        NttArena::Mark m;
        ~Guard() { a.restore(m); }
    } guard{ar, base_mk};

    // Быстрая ветка: произведение и редукция целиком в частотной области.
    // Строки P_hat[k] хранятся как три NTT-образа (по модулям m1,m2,m3);
    // вычитание lead*f_j редукции делается точечно в частотной области, а
    // обратное NTT + CRT + перенос в базу q выполняются один раз на строку,
    // когда она нужна как старший коэффициент (или уже как результат).
    if (max_f > 0) {
        const size_t stride = std::max(ntt_len_prod, ntt_len_red);
        const size_t freq_bytes = 3 * (2 * d - 1) * stride * sizeof(u32);
        if (stride <= kNttMaxLen && freq_bytes <= (size_t{1} << 29)) {
            const NttMod *mds[3] = {&ntt_mod1(), &ntt_mod2(), &ntt_mod3()};
            const NttCrtConst &crtc = ntt_crt_const();
            const bool square = (&A == &B);
            const size_t n_trans = square ? d : 2 * d;
            const u32 nt = (ar.pool.size() > 1 && stride >= kNttParallelMin)
                               ? ar.pool.size()
                               : 1;
            // Резервируем всё заранее: указатели в арене не должны
            // инвалидироваться при последующих take.
            ar.reserveNtt(ar.usedNtt + (3 * (2 * d - 1) + n_trans + 1) * stride);
            ar.reserve32(ar.used32 + 3 * K);
            u32 *Phat = ar.takeNtt(3 * (2 * d - 1) * stride);
            u32 *trans = ar.takeNtt(n_trans * stride);
            u32 *lh = ar.takeNtt(stride);
            u32 *scratch1 = ar.take32(K);
            u32 *scratch2 = ar.take32(K);
            u32 *lead_buf = ar.take32(K);
            auto row_mod = [&](size_t k, int mi) -> u32 * {
                return Phat + (k * 3 + static_cast<size_t>(mi)) * stride;
            };
            auto Ahat = [&](size_t i) -> u32 * { return trans + i * stride; };
            auto Bhat = [&](size_t j) -> u32 * {
                return square ? trans + j * stride : trans + (d + j) * stride;
            };

            // --- Прямые NTT коэффициентов A,B и произведение в частотной
            // области (без обратных NTT на этом шаге).
            for (int mi = 0; mi < 3; ++mi) {
                const NttMod &mod = *mds[mi];
                const u64 p = mod.p;
                const u64 im = mod.im;
                for (size_t i = 0; i < d; ++i) {
                    if (stop_requested())
                        return zero_result();
                    u32 *row = Ahat(i);
                    std::fill_n(row, stride, static_cast<u32>(0));
                    const size_t lim =
                        i < A.size() ? std::min({A[i].size(), K, max_a}) : 0;
                    for (size_t t = 0; t < lim; ++t)
                        row[t] = A[i][t];
                    if (!ntt_parallel_ptr(row, stride, mod, false, &ar.pool))
                        return zero_result();
                }
                if (!square) {
                    for (size_t j = 0; j < d; ++j) {
                        if (stop_requested())
                            return zero_result();
                        u32 *row = Bhat(j);
                        std::fill_n(row, stride, static_cast<u32>(0));
                        const size_t lim =
                            j < B.size() ? std::min({B[j].size(), K, max_b}) : 0;
                        for (size_t t = 0; t < lim; ++t)
                            row[t] = B[j][t];
                        if (!ntt_parallel_ptr(row, stride, mod, false, &ar.pool))
                            return zero_result();
                    }
                }
                for (size_t k = 0; k < 2 * d - 1; ++k) {
                    if (stop_requested())
                        return zero_result();
                    const int i_lo = std::max<int>(
                        0, static_cast<int>(k) - static_cast<int>(d - 1));
                    const int i_hi =
                        std::min<int>(static_cast<int>(d - 1), static_cast<int>(k));
                    u32 *dst = row_mod(k, mi);
                    auto sum_job = [&](u32 tid) {
                        const size_t lo = stride * tid / nt;
                        const size_t hi = stride * (tid + 1) / nt;
                        for (size_t t = lo; t < hi; ++t) {
                            if ((t & 0x3FFFF) == 0 && stop_requested())
                                return;
                            u64 acc = 0;
                            for (int ii = i_lo; ii <= i_hi; ++ii) {
                                const size_t i = static_cast<size_t>(ii);
                                const size_t j = k - i;
                                acc += ntt_mul_b(Ahat(i)[t], Bhat(j)[t], p, im);
                                if (acc >= p)
                                    acc -= p;
                            }
                            dst[t] = static_cast<u32>(acc);
                        }
                    };
                    if (nt > 1)
                        ar.pool.run(sum_job);
                    else
                        sum_job(0);
                    if (stop_requested())
                        return zero_result();
                }
            }

            // --- Кэш образов f_rq (общий с обычной веткой).
            const bool cache_hit = ar.cache_f_id == static_cast<const void *>(&f_rq)
                                   && ar.cache_K == K && ar.cache_d == d
                                   && ar.cache_ntt_len == stride;
            if (!cache_hit) {
                ar.cache_fhat.resize(3 * d * stride);
                for (int mi = 0; mi < 3; ++mi) {
                    const NttMod &mod = *mds[mi];
                    for (size_t j = 0; j < d; ++j) {
                        if (stop_requested())
                            return zero_result();
                        u32 *dst = ar.cache_fhat.data()
                                   + (static_cast<size_t>(mi) * d + j) * stride;
                        std::fill_n(dst, stride, static_cast<u32>(0));
                        const size_t lim =
                            j < f_rq.size() ? std::min(f_rq[j].size(), K) : 0;
                        for (size_t t = 0; t < lim; ++t)
                            dst[t] = f_rq[j][t];
                        if (!ntt_parallel_ptr(dst, stride, mod, false, &ar.pool))
                            return zero_result();
                    }
                }
                ar.cache_f_id = static_cast<const void *>(&f_rq);
                ar.cache_K = K;
                ar.cache_d = d;
                ar.cache_ntt_len = stride;
            }
            const u32 *fhat = ar.cache_fhat.data();
            const __int128 crt_mod =
                crtc.p1p2 * static_cast<__int128>(ntt_mod3().p);
            const __int128 crt_half = crt_mod / 2;
            const u64 invq =
                static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);

            // Восстановление строки row из трёх образов в цифры базы q.
            // Коэффициенты в частотной области могут быть отрицательными
            // (после вычитаний редукции), поэтому CRT-остаток трактуем как
            // знаковый по модулю P = p1*p2*p3 и переносим знаковым делением.
            auto normalize_row = [&](size_t row, u32 *dst) -> bool {
                for (int mi = 0; mi < 3; ++mi) {
                    const NttMod &mod = *mds[mi];
                    u32 *slice = row_mod(row, mi);
                    if (!ntt_parallel_ptr(slice, stride, mod, true, &ar.pool))
                        return false;
                    if (stop_requested())
                        return false;
                    if (mi < 2) {
                        u32 *drow = (mi == 0) ? scratch1 : scratch2;
                        for (size_t t = 0; t < K; ++t)
                            drow[t] = slice[t];
                    } else {
                        __int128 carry = 0;
                        for (size_t t = 0; t < K; ++t) {
                            if ((t & 0xFFFF) == 0 && stop_requested())
                                return false;
                            __int128 val = crtc.restore(
                                scratch1[t], scratch2[t], slice[t]);
                            if (val > crt_half)
                                val -= crt_mod;
                            const __int128 cur = carry + val;
                            u32 digit = 0;
                            if (cur >= 0) {
                                unsigned __int128 quot = 0;
                                ntt_divmod_q(
                                    static_cast<unsigned __int128>(cur), q, invq,
                                    digit, quot);
                                carry = static_cast<__int128>(quot);
                            } else {
                                const unsigned __int128 mag =
                                    static_cast<unsigned __int128>(-cur);
                                unsigned __int128 quot = 0;
                                u32 rem = 0;
                                ntt_divmod_q(mag, q, invq, rem, quot);
                                if (rem == 0) {
                                    digit = 0;
                                    carry = -static_cast<__int128>(quot);
                                } else {
                                    digit = q - rem;
                                    carry = -static_cast<__int128>(quot + 1);
                                }
                            }
                            dst[t] = digit;
                        }
                    }
                }
                return true;
            };

            // --- Мономиальная редукция старших строк в частотной области.
            for (int ii = static_cast<int>(2 * d - 2);
                 ii >= static_cast<int>(d); --ii) {
                if (stop_requested())
                    return zero_result();
                const size_t i = static_cast<size_t>(ii);
                if (!normalize_row(i, lead_buf))
                    return zero_result();
                size_t lead_len = K;
                while (lead_len > 0 && lead_buf[lead_len - 1] == 0)
                    --lead_len;
                if (lead_len == 0)
                    continue;
                for (int mi = 0; mi < 3; ++mi) {
                    if (stop_requested())
                        return zero_result();
                    const NttMod &mod = *mds[mi];
                    const u64 p = mod.p;
                    const u64 im = mod.im;
                    std::fill_n(lh, stride, static_cast<u32>(0));
                    for (size_t t = 0; t < lead_len; ++t)
                        lh[t] = lead_buf[t];
                    if (!ntt_parallel_ptr(lh, stride, mod, false, &ar.pool))
                        return zero_result();
                    for (size_t j = 0; j < d; ++j) {
                        if (f_lens[j] == 0)
                            continue;
                        if (stop_requested())
                            return zero_result();
                        const size_t target_row = i - d + j;
                        u32 *dst = row_mod(target_row, mi);
                        const u32 *fh =
                            fhat + (static_cast<size_t>(mi) * d + j) * stride;
                        auto sub_job = [&](u32 tid) {
                            const size_t lo = stride * tid / nt;
                            const size_t hi = stride * (tid + 1) / nt;
                            for (size_t t = lo; t < hi; ++t) {
                                if ((t & 0xFFFF) == 0 && stop_requested())
                                    return;
                                const u64 prod = ntt_mul_b(lh[t], fh[t], p, im);
                                const u64 v = dst[t];
                                dst[t] = static_cast<u32>(
                                    v >= prod ? v - prod : v + p - prod);
                            }
                        };
                        if (nt > 1)
                            ar.pool.run(sub_job);
                        else
                            sub_job(0);
                        if (stop_requested())
                            return zero_result();
                    }
                }
            }

            std::vector<RadixQ> out(d, RadixQ(K, 0));
            for (size_t row = 0; row < d; ++row) {
                if (stop_requested())
                    return zero_result();
                if (!normalize_row(row, out[row].data()))
                    return zero_result();
            }
            return out;
        }
    }

    const NttMod *mods[3] = {&ntt_mod1(), &ntt_mod2(), &ntt_mod3()};
    const NttCrtConst &crt = ntt_crt_const();
    const size_t R = 2 * d - 1;

    // Для больших длин выгодно накапливать вычитания редукции в частотной
    // области: нормализуем (обратное NTT + CRT + перенос) каждую строку P
    // один раз, а не каждое произведение lead*f_j. При превышении бюджета
    // памяти (гигантские K) остаётся покоэффициентная ветка.
    const size_t delta_bytes =
        max_f > 0 ? (R - 1) * 3 * ntt_len_red * sizeof(u32) : 0;
    const bool use_delta = delta_bytes > 0 && delta_bytes <= (size_t{1} << 28);
    const size_t delta_words =
        use_delta ? static_cast<size_t>(R - 1) * 3 * ntt_len_red : 0;

    // P[k] после произведения — цифры RadixQ коэффициента P_k. Резервируем
    // всё сразу, чтобы указатели не инвалидировались ростом mem32.
    ar.reserve32(ar.used32 + R * K + 2 * K + delta_words);
    u32 *P = ar.take32(R * K);

    // --- Произведение A*B в NTT-области и CRT для P_0..P_{2d-2} ---
    if (!poly_ntt_product_into(A, B, q, K, d, max_a, max_b, ntt_len_prod, ar, P))
        return zero_result();
    if (stop_requested())
        return zero_result();

    // Две полосы K под восстановление вычетов при редукции.
    u32 *scratch = ar.take32(2 * K);
    u32 *delta = use_delta ? ar.take32(delta_words) : nullptr;

    // --- Редукция по f_rq в NTT-области: lead * f_j через кэш образов f ---
    if (max_f > 0) {
        NttArena::Mark red_mk = ar.mark();
        struct RedGuard
        {
            NttArena &a;
            NttArena::Mark m;
            ~RedGuard() { a.restore(m); }
        } rguard{ar, red_mk};
        ar.reserveNtt(ar.usedNtt + 4 * ntt_len_red);
        const size_t red_stride = ntt_len_red;
        u32 *lead_hat = ar.takeNtt(3 * red_stride);
        u32 *tmp = ar.takeNtt(red_stride);
        const u32 nt =
            (ar.pool.size() > 1 && red_stride >= kNttParallelMin) ? ar.pool.size() : 1;

        const bool cache_hit = ar.cache_f_id == static_cast<const void *>(&f_rq)
                               && ar.cache_K == K && ar.cache_d == d
                               && ar.cache_ntt_len == red_stride;
        if (!cache_hit) {
            ar.cache_fhat.resize(3 * d * red_stride);
            for (int mi = 0; mi < 3; ++mi) {
                const NttMod &mod = *mods[mi];
                for (size_t j = 0; j < d; ++j) {
                    if (stop_requested())
                        return zero_result();
                    std::fill_n(tmp, red_stride, static_cast<u32>(0));
                    const size_t lim =
                        j < f_rq.size() ? std::min(f_rq[j].size(), K) : 0;
                    for (size_t t = 0; t < lim; ++t)
                        tmp[t] = f_rq[j][t];
                    if (!ntt_parallel_ptr(tmp, red_stride, mod, false, &ar.pool))
                        return zero_result();
                    u32 *dst = ar.cache_fhat.data()
                               + (static_cast<size_t>(mi) * d + j) * red_stride;
                    for (size_t t = 0; t < red_stride; ++t)
                        dst[t] = static_cast<u32>(tmp[t]);
                }
            }
            ar.cache_f_id = static_cast<const void *>(&f_rq);
            ar.cache_K = K;
            ar.cache_d = d;
            ar.cache_ntt_len = red_stride;
        }
        const u32 *fhat = ar.cache_fhat.data();

        if (use_delta) {
            std::vector<char> active(R - 1, 0);
            auto normalize_row = [&](size_t row) -> bool {
                u32 *target = P + row * K;
                const u32 *drow = delta + row * 3 * red_stride;
                for (int mi = 0; mi < 3; ++mi) {
                    if (stop_requested())
                        return false;
                    const NttMod &mod = *mods[mi];
                    const u32 *src = drow + static_cast<size_t>(mi) * red_stride;
                    for (size_t t = 0; t < red_stride; ++t)
                        tmp[t] = src[t];
                    if (!ntt_parallel_ptr(tmp, red_stride, mod, true, &ar.pool))
                        return false;
                    if (mi < 2) {
                        u32 *dst = scratch + static_cast<size_t>(mi) * K;
                        for (size_t t = 0; t < K; ++t)
                            dst[t] = tmp[t];
                    } else {
                        const u32 *r1row = scratch;
                        const u32 *r2row = scratch + K;
                        unsigned __int128 carry = 0;
                        const u64 invq = static_cast<u64>(
                            (static_cast<unsigned __int128>(1) << 64) / q);
                        u64 borrow = 0;
                        for (size_t t = 0; t < K; ++t) {
                            if ((t & 0xFFFF) == 0 && stop_requested())
                                return false;
                            const unsigned __int128 cur =
                                carry
                                + static_cast<unsigned __int128>(
                                    crt.restore(r1row[t], r2row[t], tmp[t]));
                            u32 rem = 0;
                            ntt_divmod_q(cur, q, invq, rem, carry);
                            i64 val = static_cast<i64>(target[t])
                                      - static_cast<i64>(rem)
                                      - static_cast<i64>(borrow);
                            if (val < 0) {
                                val += q;
                                borrow = 1;
                            } else {
                                borrow = 0;
                            }
                            target[t] = static_cast<u32>(val);
                        }
                    }
                }
                return true;
            };

            for (int ii = static_cast<int>(2 * d - 2); ii >= static_cast<int>(d); --ii) {
                if (stop_requested())
                    return zero_result();
                const size_t i = static_cast<size_t>(ii);
                if (i < R - 1 && active[i]) {
                    if (!normalize_row(i))
                        return zero_result();
                }
                u32 *lead_row = P + i * K;
                size_t lead_len = K;
                while (lead_len > 0 && lead_row[lead_len - 1] == 0)
                    --lead_len;
                if (lead_len == 0)
                    continue;
                for (int mi = 0; mi < 3; ++mi) {
                    const NttMod &mod = *mods[mi];
                    u32 *lh = lead_hat + static_cast<size_t>(mi) * red_stride;
                    std::fill_n(lh, red_stride, static_cast<u32>(0));
                    for (size_t t = 0; t < lead_len; ++t)
                        lh[t] = lead_row[t];
                    if (!ntt_parallel_ptr(lh, red_stride, mod, false, &ar.pool))
                        return zero_result();
                }
                for (size_t j = 0; j < d; ++j) {
                    if (f_lens[j] == 0)
                        continue;
                    const size_t target_row = i - d + j;
                    if (!active[target_row]) {
                        std::fill_n(delta + target_row * 3 * red_stride,
                                    3 * red_stride, static_cast<u32>(0));
                        active[target_row] = 1;
                    }
                    u32 *drow = delta + target_row * 3 * red_stride;
                    for (int mi = 0; mi < 3; ++mi) {
                        if (stop_requested())
                            return zero_result();
                        const NttMod &mod = *mods[mi];
                        const u64 p = mod.p;
                        const u64 im = mod.im;
                        const u32 *lh = lead_hat + static_cast<size_t>(mi) * red_stride;
                        const u32 *fh =
                            fhat + (static_cast<size_t>(mi) * d + j) * red_stride;
                        u32 *dh = drow + static_cast<size_t>(mi) * red_stride;
                        auto add_job = [&](u32 tid) {
                            const size_t lo = red_stride * tid / nt;
                            const size_t hi = red_stride * (tid + 1) / nt;
                            for (size_t t = lo; t < hi; ++t) {
                                if ((t & 0xFFFF) == 0 && stop_requested())
                                    return;
                                const u64 prod =
                                    ntt_mul_b(lh[t], fh[t], p, im);
                                const u64 sum = static_cast<u64>(dh[t]) + prod;
                                dh[t] = static_cast<u32>(sum >= p ? sum - p : sum);
                            }
                        };
                        if (nt > 1)
                            ar.pool.run(add_job);
                        else
                            add_job(0);
                        if (stop_requested())
                            return zero_result();
                    }
                }
            }
            for (size_t row = 0; row < d; ++row) {
                if (active[row]) {
                    if (!normalize_row(row))
                        return zero_result();
                }
            }
        } else {
            for (int ii = static_cast<int>(2 * d - 2); ii >= static_cast<int>(d); --ii) {
                if (stop_requested())
                    return zero_result();
                const size_t i = static_cast<size_t>(ii);
                u32 *lead_row = P + i * K;
                size_t lead_len = K;
                while (lead_len > 0 && lead_row[lead_len - 1] == 0)
                    --lead_len;
                if (lead_len == 0)
                    continue;
                for (int mi = 0; mi < 3; ++mi) {
                    const NttMod &mod = *mods[mi];
                    u32 *lh = lead_hat + static_cast<size_t>(mi) * red_stride;
                    std::fill_n(lh, red_stride, static_cast<u32>(0));
                    for (size_t t = 0; t < lead_len; ++t)
                        lh[t] = lead_row[t];
                    if (!ntt_parallel_ptr(lh, red_stride, mod, false, &ar.pool))
                        return zero_result();
                }
                for (size_t j = 0; j < d; ++j) {
                    if (f_lens[j] == 0)
                        continue;
                    u32 *target = P + (i - d + j) * K;
                    for (int mi = 0; mi < 3; ++mi) {
                        if (stop_requested())
                            return zero_result();
                        const NttMod &mod = *mods[mi];
                        const u64 p = mod.p;
                        const u32 *lh = lead_hat + static_cast<size_t>(mi) * red_stride;
                        const u32 *fh =
                            fhat + (static_cast<size_t>(mi) * d + j) * red_stride;
                        auto mul_job = [&](u32 tid) {
                            const size_t lo = red_stride * tid / nt;
                            const size_t hi = red_stride * (tid + 1) / nt;
                            for (size_t t = lo; t < hi; ++t) {
                                if ((t & 0xFFFF) == 0 && stop_requested())
                                    return;
                                tmp[t] = static_cast<u32>(
                                    ntt_mul_fast(lh[t], static_cast<u64>(fh[t]), mod));
                            }
                        };
                        if (nt > 1)
                            ar.pool.run(mul_job);
                        else
                            mul_job(0);
                        if (stop_requested())
                            return zero_result();
                        if (!ntt_parallel_ptr(tmp, red_stride, mod, true, &ar.pool))
                            return zero_result();
                        if (mi < 2) {
                            u32 *dst = scratch + static_cast<size_t>(mi) * K;
                            for (size_t t = 0; t < K; ++t)
                                dst[t] = tmp[t];
                        } else {
                            const u32 *r1row = scratch;
                            const u32 *r2row = scratch + K;
                            unsigned __int128 carry = 0;
                            const u64 invq = static_cast<u64>(
                                (static_cast<unsigned __int128>(1) << 64) / q);
                            u64 borrow = 0;
                            for (size_t t = 0; t < K; ++t) {
                                if ((t & 0xFFFF) == 0 && stop_requested())
                                    return zero_result();
                                const unsigned __int128 cur =
                                    carry
                                    + static_cast<unsigned __int128>(
                                        crt.restore(r1row[t], r2row[t], tmp[t]));
                                u32 rem = 0;
                                ntt_divmod_q(cur, q, invq, rem, carry);
                                const u64 digit = rem;
                                i64 val = static_cast<i64>(target[t])
                                          - static_cast<i64>(digit)
                                          - static_cast<i64>(borrow);
                                if (val < 0) {
                                    val += q;
                                    borrow = 1;
                                } else {
                                    borrow = 0;
                                }
                                target[t] = static_cast<u32>(val);
                            }
                        }
                    }
                }
            }
        }
    }

    std::vector<RadixQ> out(d);
    for (size_t i = 0; i < d; ++i)
        out[i].assign(P + i * K, P + i * K + K);
    return out;
}

inline bool rq_is_zero(const RadixQ &a)
{
    for (u32 x : a)
        if (x != 0)
            return false;
    return true;
}

inline RadixQ rq_pow_rq(RadixQ base, size_t e, u32 q, size_t K,
                        NttArena *arena = nullptr)
{
    RadixQ res(K, 0);
    res[0] = 1 % q;
    while (e > 0) {
        if (e & 1u)
            res = rq_mul(res, base, q, K, arena);
        e >>= 1;
        if (e > 0)
            base = rq_mul(base, base, q, K, arena);
    }
    return res;
}

// Умножение полиномов A и B (степени < d) в кольце Z[x]/(f) по модулю q^K
// для НЕМОНИЧЕСКОГО f = c_d*x^d + sum_{j<d} c_j*x^j БЕЗ деления на c_d.
//
// Вместо редукции a_i * f_monic (где f_monic содержит плотный обратный
// c_d^{-1} mod q^K и каждый шаг растягивает коэффициенты до q^K) используется
// псевдоредукция: P <- c_d*P - a_i*x^{i-d}*f. Старший член при этом
// сокращается, а коэффициенты остаются малыми целыми (как при c_d == 1),
// поэтому точность k_lvl растёт линейно с размером поддерева.
//
// Результат сравним с c_d^{steps_out} * A * B по модулю f (watch: не по
// модулю f_monic, а по модулю исходного f). Если старший коэффициент на
// очередном шаге равен нулю, шаг пропускается (лишнего множителя c_d нет).
inline std::vector<RadixQ> poly_pseudo_mul_radix_q(const std::vector<RadixQ> &A,
                                                   const std::vector<RadixQ> &B,
                                                   const std::vector<RadixQ> &f_raw, u32 cd,
                                                   u32 q, size_t k_lvl, size_t d,
                                                   size_t &steps_out,
                                                   NttArena *arena = nullptr,
                                                   const std::vector<bool> *f_neg = nullptr)
{
    steps_out = 0;
    auto trim_len = [&](const RadixQ &v) -> size_t {
        size_t n = std::min(v.size(), k_lvl);
        while (n > 0 && v[n - 1] == 0)
            --n;
        return n;
    };
    size_t max_a = 0, max_b = 0;
    for (size_t i = 0; i < d && i < A.size(); ++i)
        max_a = std::max(max_a, trim_len(A[i]));
    for (size_t j = 0; j < d && j < B.size(); ++j)
        max_b = std::max(max_b, trim_len(B[j]));
    const size_t R = 2 * d - 1;
    const size_t need_prod = (max_a && max_b) ? max_a + max_b - 1 : 0;
    const size_t ntt_len_prod = need_prod ? ntt_next_pow2(need_prod) : 0;
    constexpr size_t kNttMaxLen = size_t{1} << 25;
    const bool use_ntt = k_lvl > poly_ntt_threshold() && max_a > 0 && max_b > 0
                         && q < ntt_mod2().p && ntt_len_prod <= kNttMaxLen;
    std::vector<RadixQ> prod;
    // Арена должна жить до конца псевдоредукции: на неё опирается par_red.
    std::optional<NttArena> local_arena;
    if (use_ntt) {
        if (!arena) {
            local_arena.emplace();
            arena = &*local_arena;
        }
        NttArena &ar = *arena;
        const NttArena::Mark mk = ar.mark();
        ar.reserve32(ar.used32 + R * k_lvl);
        u32 *P = ar.take32(R * k_lvl);
        if (!poly_ntt_product_into(A, B, q, k_lvl, d, max_a, max_b, ntt_len_prod, ar, P))
            return std::vector<RadixQ>(d, RadixQ(k_lvl, 0));
        if (stop_requested())
            return std::vector<RadixQ>(d, RadixQ(k_lvl, 0));
        prod.assign(R, RadixQ(k_lvl));
        for (size_t r = 0; r < R; ++r)
            std::copy_n(P + r * k_lvl, k_lvl, prod[r].begin());
        ar.restore(mk);
    } else {
        prod.assign(R, RadixQ(k_lvl, 0));
        const unsigned __int128 q1 = q > 0 ? q - 1 : 0;
        const unsigned __int128 acc_bound =
            static_cast<unsigned __int128>(d) * k_lvl * q1 * q1;
        if (acc_bound < (static_cast<unsigned __int128>(1) << 62)) {
            // Школьное произведение: копим сырую свёртку P_k по всем i+j=k
            // в u64 и делаем один перенос в базу q на строку вместо d
            // промежуточных rq_mul + rq_add.
            std::vector<u64> acc(k_lvl);
            const u64 invq =
                static_cast<u64>((static_cast<unsigned __int128>(1) << 64) / q);
            for (size_t k = 0; k < R; ++k) {
                if (stop_requested())
                    break;
                std::fill(acc.begin(), acc.end(), 0);
                const size_t i_lo = k >= d - 1 ? k - (d - 1) : 0;
                const size_t i_hi = std::min<size_t>(d - 1, k);
                for (size_t i = i_lo; i <= i_hi; ++i) {
                    const size_t j = k - i;
                    if (i >= A.size() || j >= B.size())
                        continue;
                    const RadixQ &ai = A[i];
                    const RadixQ &bj = B[j];
                    if (rq_is_zero(ai) || rq_is_zero(bj))
                        continue;
                    const size_t al = std::min(ai.size(), k_lvl);
                    const size_t bl = std::min(bj.size(), k_lvl);
                    for (size_t a = 0; a < al; ++a) {
                        const u64 av = ai[a];
                        if (av == 0)
                            continue;
                        const size_t mb = std::min(bl, k_lvl - a);
                        for (size_t b = 0; b < mb; ++b)
                            acc[a + b] += av * bj[b];
                    }
                }
                u64 carry = 0;
                for (size_t t = 0; t < k_lvl; ++t) {
                    u32 rem = 0;
                    carry = ntt_divmod_u64(acc[t] + carry, q, invq, rem);
                    prod[k][t] = rem;
                }
            }
        } else {
            for (size_t i = 0; i < d; ++i) {
                if (stop_requested())
                    break;
                if (i >= A.size() || rq_is_zero(A[i]))
                    continue;
                for (size_t j = 0; j < d; ++j) {
                    if (j >= B.size() || rq_is_zero(B[j]))
                        continue;
                    const RadixQ term = rq_mul(A[i], B[j], q, k_lvl, arena);
                    prod[i + j] = rq_add(prod[i + j], term, q, k_lvl);
                }
            }
        }
    }
    // Псевдоредукция: строки t < i независимы после сохранения lead, поэтому
    // при коротких f_raw каждую строку считаем одним проходом
    // cd*prod[t] - lead*f_raw[j] (rq_scale_sub_small) и параллелим по t.
    std::vector<size_t> fr_lens(d, 0);
    size_t max_fr_len = 0;
    for (size_t j = 0; j < d && j < f_raw.size(); ++j) {
        size_t n = std::min(f_raw[j].size(), k_lvl);
        while (n > 0 && f_raw[j][n - 1] == 0)
            --n;
        fr_lens[j] = n;
        max_fr_len = std::max(max_fr_len, n);
    }
    const bool fused_ok = rq_scale_sub_small_safe(cd, q, max_fr_len);
    const bool par_red = fused_ok && arena && arena->pool.size() > 1
                         && k_lvl >= kNttParallelMin;
    const u32 red_nt = par_red ? arena->pool.size() : 1;
    for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
        if (stop_requested())
            break;
        const size_t ii = static_cast<size_t>(i);
        if (rq_is_zero(prod[ii]))
            continue;
        // lead используется только до конца шага; строка ii дальше отбрасывается.
        RadixQ lead = std::move(prod[ii]);
        auto row_job = [&](size_t t) {
            if (stop_requested())
                return;
            const int jj = static_cast<int>(t)
                           - (static_cast<int>(ii) - static_cast<int>(d));
            const bool has_sub =
                jj >= 0 && jj < static_cast<int>(d)
                && static_cast<size_t>(jj) < f_raw.size()
                && fr_lens[static_cast<size_t>(jj)] > 0;
            const bool small_neg =
                has_sub && f_neg && static_cast<size_t>(jj) < f_neg->size()
                && (*f_neg)[static_cast<size_t>(jj)];
            if (has_sub && fused_ok) {
                const size_t j = static_cast<size_t>(jj);
                rq_scale_sub_small(prod[t], lead, f_raw[j], fr_lens[j], cd, q,
                                   k_lvl, small_neg);
            } else {
                prod[t] = rq_mul_scalar(prod[t], cd, q, k_lvl);
                if (has_sub) {
                    const size_t j = static_cast<size_t>(jj);
                    const RadixQ sub = rq_mul(lead, f_raw[j], q, k_lvl,
                                              par_red ? nullptr : arena);
                    if (small_neg)
                        prod[t] = rq_add(prod[t], sub, q, k_lvl);
                    else
                        prod[t] = rq_sub(prod[t], sub, q, k_lvl);
                }
            }
        };
        if (par_red) {
            arena->pool.run([&](u32 tid) {
                if (tid >= red_nt)
                    return;
                for (size_t t = tid; t < ii; t += red_nt) {
                    if (stop_requested())
                        return;
                    row_job(t);
                }
            });
        } else {
            for (size_t t = 0; t < ii; ++t)
                row_job(t);
        }
        if (stop_requested())
            break;
        ++steps_out;
    }
    prod.resize(d);
    return prod;
}

inline size_t binomial_bits(i64 a, u32 b)
{
    const u64 ua = static_cast<u64>(a < 0 ? -a : a);
    return static_cast<size_t>(std::max<int>(std::bit_width(ua), std::bit_width(b)));
}

template <typename T>
class SqrtComputer
{
public:
    SqrtComputer(const T &n, const PolyModel<T> &model)
        : m_n(n), m_model(model), m_d(model.d)
    {
        m_coeffs = model.coeffs;
        m_neg = model.neg;
        if (m_neg.size() != m_coeffs.size())
            m_neg.assign(m_coeffs.size(), false);
        m_m = model.m;
        // f'(m) mod N с учётом знаков коэффициентов
        T deriv(0);
        T m_pow(1);
        for (int i = 1; i <= m_d; ++i) {
            T term = ::bignum::ops::div_r(m_coeffs[static_cast<size_t>(i)], m_n);
            ::bignum::ops::mult_mod(term, T(static_cast<u64>(i)), m_n);
            ::bignum::ops::mult_mod(term, m_pow, m_n);
            if (coeff_neg(static_cast<size_t>(i))) {
                if (deriv >= term)
                    deriv = deriv - term;
                else
                    deriv = m_n - (term - deriv);
            } else {
                deriv = deriv + term;
                if (deriv >= m_n)
                    deriv = deriv - m_n;
            }
            ::bignum::ops::mult_mod(m_pow, m_m, m_n);
        }
        m_deriv_m = deriv;
        m_coeff_bits = 0;
        for (const auto &c : m_coeffs)
            m_coeff_bits = std::max<size_t>(m_coeff_bits, c.bit_width());
    }

    // X = f'(m) * prod p^(e/2) mod N (рациональная сторона).
    std::optional<T> rational_x(const std::vector<const Relation *> &rels) const
    {
        // Индексы RFB и значения больших простых — разные пространства ключей,
        // поэтому считаем их раздельно.
        std::unordered_map<u32, u32> fb_powers; // индекс в RFB -> показатель
        std::unordered_map<u32, u32> lp_powers; // само простое -> показатель
        for (const Relation *r : rels) {
            for (size_t i = 0; i < r->rat_idx.size(); ++i)
                fb_powers[r->rat_idx[i]] += r->rat_pow[i];
            for (const auto &e : r->lp_rat)
                lp_powers[e.first] += e.second;
        }
        T x(1);
        for (const auto &kv : fb_powers) {
            if (stop_requested())
                return std::nullopt;
            const u32 half = kv.second / 2;
            if (half == 0)
                continue;
            if (kv.first >= m_p_rat.size())
                return std::nullopt;
            T v(m_p_rat[kv.first]);
            ::bignum::ops::int_power_mod(v, T(static_cast<u64>(half)), m_n);
            ::bignum::ops::mult_mod(x, v, m_n);
        }
        for (const auto &kv : lp_powers) {
            const u32 half = kv.second / 2;
            if (half == 0)
                continue;
            T v(kv.first);
            ::bignum::ops::int_power_mod(v, T(static_cast<u64>(half)), m_n);
            ::bignum::ops::mult_mod(x, v, m_n);
        }
        T out = x;
        // Неунитарный f: корень (алгебраическая сторона) домножен в lift_root
        // на c_d^L, поэтому X надо домножить на ту же величину — иначе gcd(X-Y)
        // не сработает. L считается так же, как в lift_root (см. lc_scale_exp).
        const u32 cd = static_cast<u32>(m_coeffs[static_cast<size_t>(m_d)].word(0));
        if (cd != 1 && cd != 0) {
            size_t pairs = 0;
            for (const Relation *r : rels)
                pairs += r->ab.size();
            const size_t lexp = lc_scale_exp(pairs, static_cast<size_t>(m_d));
            T sc(static_cast<u64>(cd));
            ::bignum::ops::int_power_mod(sc, T(static_cast<u64>(lexp)), m_n);
            ::bignum::ops::mult_mod(out, sc, m_n);
        }
        ::bignum::ops::mult_mod(out, m_deriv_m, m_n);
        return out;
    }

    // Y: квадратный корень из f'(alpha)^2 * prod(a - b*alpha).
    std::optional<T> algebraic_y(const std::vector<const Relation *> &rels) const
    {
        std::vector<std::pair<i64, u32>> pairs;
        double norm_bits = 0.0;
        for (const Relation *r : rels) {
            if (stop_requested())
                return std::nullopt;
            for (const auto &ab : r->ab)
                pairs.push_back(ab);
            for (size_t k = 0; k < r->alg_idx.size(); ++k) {
                const u32 ai = r->alg_idx[k];
                if (ai < m_p_bound.size())
                    norm_bits += r->alg_pow[k]
                                 * std::log2(static_cast<double>(m_p_bound[ai]));
            }
            for (const auto &e : r->lp_alg)
                norm_bits += e.second * std::log2(static_cast<double>(alg_lp_prime(e.first)));
        }
        if (pairs.empty())
            return std::nullopt;
        if (stop_requested())
            return std::nullopt;
        return compute_sqrt(pairs, norm_bits);
    }

    void set_alg_bounds(const std::vector<u32> &bounds) { m_p_bound = bounds; }
    void set_rat_bounds(const std::vector<u32> &bounds) { m_p_rat = bounds; }

private:
    bool coeff_neg(size_t i) const
    {
        return i < m_neg.size() && m_neg[i];
    }

    std::optional<T> compute_sqrt(const std::vector<std::pair<i64, u32>> &pairs,
                                  double norm_bits) const
    {
        const size_t d = static_cast<size_t>(m_d);
        (void)norm_bits; // оценка размера нормы: K подбирается по факту
        // --- выбор q ---
        u32 q = 0;
        std::vector<u32> f_mod_q(d + 1, 0);
        const size_t q_bit_cap = std::min<size_t>(24, static_cast<size_t>(120) / std::max<size_t>(1, d));
        for (u32 cand = static_cast<u32>((u64(1) << q_bit_cap) - 1) | 1u; cand >= 2003; cand -= 2) {
            bool is_p = true;
            for (u32 div = 3; 1ULL * div * div <= cand; div += 2)
                if (cand % div == 0) {
                    is_p = false;
                    break;
                }
            if (!is_p)
                continue;
            bool ok = true;
            for (size_t i = 0; i <= d; ++i)
                f_mod_q[i] = coeff_mod_u32(m_model, i, cand);
            // Полином может быть неунитарным (c_d > 1). Для арифметики в
            // F_q[x]/(f) приводим его к моническому виду делением на c_d:
            // корни и поле от этого не меняются, а все вычисления ниже
            // (poly_mul_mod_q и т.п.) предполагают f_monic[d] == 1.
            if (f_mod_q[d] == 0 || std::gcd(static_cast<u64>(f_mod_q[d]),
                                            static_cast<u64>(cand))
                                       != 1)
                ok = false;
            if (ok) {
                const u32 inv_lead = static_cast<u32>(
                    inv_mod64(static_cast<u64>(f_mod_q[d]), static_cast<u64>(cand)));
                for (size_t i = 0; i <= d; ++i)
                    f_mod_q[i] = static_cast<u32>(
                        static_cast<u64>(f_mod_q[i]) * inv_lead % cand);
            }
            if (!ok)
                continue;
            std::vector<u32> fv(f_mod_q.begin(), f_mod_q.end());
            poly_trim_mod_q(fv);
            if (fv.size() != d + 1)
                continue;
            if (is_irreducible_mod_q_fast(fv, cand)) {
                q = cand;
                break;
            }
        }
        if (q == 0) {
            if (std::getenv("GNFS_DBG_SQRT"))
                std::fprintf(stderr, "DBG sqrt: q not found\n");
            return std::nullopt;
        }

        // --- f'(x)^2 * prod(a - b*x) в F_q ---
        // Производная — от ИСХОДНОГО f (не от монической нормировки):
        // рациональная сторона X тоже содержит f'(m). Поле — F_q[x]/(f_monic).
        std::vector<u32> f_deriv_q(d, 0);
        for (size_t i = 1; i <= d; ++i)
            f_deriv_q[i - 1] = static_cast<u32>(
                (1ULL * i * coeff_mod_u32(m_model, i, q)) % q);
        std::vector<u32> prod_q = poly_mul_mod_q(f_deriv_q, f_deriv_q, f_mod_q, q);
        size_t ab_seen = 0;
        for (const auto &ab : pairs) {
            if ((ab_seen++ & 0x3FF) == 0 && stop_requested())
                return std::nullopt;
            std::vector<u32> lin(d, 0);
            i64 a_m = ab.first % static_cast<i64>(q);
            if (a_m < 0)
                a_m += static_cast<i64>(q);
            const u32 b_m = ab.second % q;
            lin[0] = static_cast<u32>(a_m);
            lin[1] = (b_m == 0) ? 0 : (q - b_m);
            prod_q = poly_mul_mod_q(prod_q, lin, f_mod_q, q);
        }
        // Неунитарный f: подкоренное домножается на c_d^{2L} и в lift_root,
        // поэтому начальное S = 1/sqrt(P) должно считаться уже от
        // масштабированного P (иначе инвариант Ньютона не выполняется).
        {
            const u32 cd = static_cast<u32>(m_coeffs[static_cast<size_t>(d)].word(0));
            if (cd > 1) {
                const size_t lexp = lc_scale_exp(pairs.size(), static_cast<size_t>(d));
                u64 sc = 1;
                u64 base = cd % q;
                size_t e = 2 * lexp;
                while (e > 0) {
                    if (e & 1u)
                        sc = sc * base % q;
                    base = base * base % q;
                    e >>= 1;
                }
                const u32 sc32 = static_cast<u32>(sc);
                if (sc32 != 1)
                    for (auto &c : prod_q)
                        c = static_cast<u32>(1ULL * c * sc32 % q);
            }
        }

        U128 q_pow(1);
        for (size_t i = 0; i < d; ++i)
            q_pow = q_pow * U128(q);

        auto is_field_one = [&](const std::vector<u32> &v) {
            if (v[0] != 1)
                return false;
            for (size_t i = 1; i < d; ++i)
                if (v[i] != 0)
                    return false;
            return true;
        };
        auto is_field_zero = [&](const std::vector<u32> &v) {
            for (size_t i = 0; i < d; ++i)
                if (v[i] != 0)
                    return false;
            return true;
        };
        auto poly_pow_field = [&](std::vector<u32> base, U128 e) {
            std::vector<u32> res(d, 0);
            res[0] = 1;
            while (e > U128(0)) {
                if ((e.to_u64() & 1) != 0)
                    res = poly_mul_mod_q(res, base, f_mod_q, q);
                base = poly_mul_mod_q(base, base, f_mod_q, q);
                e >>= 1;
            }
            return res;
        };
        auto field_sqrt = [&](const std::vector<u32> &a) -> std::optional<std::vector<u32>> {
            if (is_field_zero(a))
                return std::vector<u32>(d, 0);
            U128 t = q_pow - U128(1);
            u32 S = 0;
            while ((t.to_u64() & 1) == 0) {
                t >>= 1;
                ++S;
            }
            if (S == 1) {
                auto s = poly_pow_field(a, (q_pow + U128(1)) >> 2);
                auto sq = poly_mul_mod_q(s, s, f_mod_q, q);
                return (sq == a) ? std::optional<std::vector<u32>>(s) : std::nullopt;
            }
            const U128 exp_legendre = t << (S - 1);
            std::vector<u32> z;
            bool found = false;
            for (u32 c = 0; c < q && !found; ++c) {
                std::vector<u32> cand(d, 0);
                cand[0] = c;
                if (d > 1)
                    cand[1] = 1;
                auto leg = poly_pow_field(cand, exp_legendre);
                if (!is_field_one(leg)) {
                    z = std::move(cand);
                    found = true;
                }
            }
            if (!found)
                return std::nullopt;

            std::vector<u32> R = poly_pow_field(a, (t + U128(1)) >> 1);
            std::vector<u32> b = poly_pow_field(a, t);
            std::vector<u32> c = poly_pow_field(z, t);
            u32 r = S;
            while (!is_field_one(b)) {
                u32 i = 0;
                std::vector<u32> b_pow = b;
                while (i < r) {
                    if (is_field_one(b_pow))
                        break;
                    b_pow = poly_mul_mod_q(b_pow, b_pow, f_mod_q, q);
                    ++i;
                }
                if (i == 0 || i >= r)
                    return std::nullopt;
                std::vector<u32> t2 = c;
                for (u32 k = 0; k + 1 < r - i; ++k)
                    t2 = poly_mul_mod_q(t2, t2, f_mod_q, q);
                R = poly_mul_mod_q(R, t2, f_mod_q, q);
                const auto t2_sq = poly_mul_mod_q(t2, t2, f_mod_q, q);
                b = poly_mul_mod_q(b, t2_sq, f_mod_q, q);
                c = t2_sq;
                r = i;
            }
            const auto sq = poly_mul_mod_q(R, R, f_mod_q, q);
            return (sq == a) ? std::optional<std::vector<u32>>(R) : std::nullopt;
        };
        auto compute_inv_sqrt =
            [&](const std::vector<u32> &p_in) -> std::optional<std::vector<u32>> {
            if (is_field_zero(p_in))
                return std::nullopt;
            return field_sqrt(poly_pow_field(p_in, q_pow - U128(2)));
        };

        bool negate_prod = false;
        std::vector<u32> inv_sqrt_q;
        bool sqrt_field_ok = false;
        for (int attempt = 0; attempt < 2 && !sqrt_field_ok; ++attempt) {
            if (attempt == 1) {
                negate_prod = true;
                for (size_t i = 0; i < d; ++i)
                    if (prod_q[i] != 0)
                        prod_q[i] = q - prod_q[i];
            }
            auto s_opt = compute_inv_sqrt(prod_q);
            if (!s_opt)
                continue;
            const auto sq_q = poly_mul_mod_q(*s_opt, *s_opt, f_mod_q, q);
            const auto check_one = poly_mul_mod_q(prod_q, sq_q, f_mod_q, q);
            if (is_field_one(check_one)) {
                inv_sqrt_q = std::move(*s_opt);
                sqrt_field_ok = true;
            }
        }
        if (!sqrt_field_ok) {
            if (std::getenv("GNFS_DBG_SQRT"))
                std::fprintf(stderr, "DBG sqrt: prod not square mod q=%u (pairs=%zu)\n",
                             q, pairs.size());
            return std::nullopt;
        }

        // Оценка размера коэффициентов корня. Для любого вложения
        //   |sigma_i(u)| <= prod (|a| + b|sigma_i|) <= prod (|a| + b R),
        // где R — граница Коши для корней f. Коэффициенты gamma (в степенном
        // базисе) не превосходят max_i |sigma_i(gamma)| = sqrt(|sigma_i(u)|),
        // поэтому B/2 с небольшим запасом достаточно. Это устраняет
        // «недобор точности» на полиномах с сильно разными по модулю корнями
        // (у base-m полинома один корень ~ m, остальные маленькие).
        long double root_bound = 1.0L;
        {
            const long double lead = to_long_double_u(m_coeffs[d]);
            if (lead > 0.0L) {
                for (size_t i = 0; i < d; ++i) {
                    const long double cl = std::fabs(to_long_double_u(m_coeffs[i]) / lead);
                    if (cl + 1.0L > root_bound)
                        root_bound = cl + 1.0L;
                }
            }
        }
        double pair_bits = 0.0;
        for (const auto &ab : pairs) {
            const u64 ua = static_cast<u64>(ab.first < 0 ? -ab.first : ab.first);
            const long double v = static_cast<long double>(ua) + static_cast<long double>(ab.second) * root_bound;
            pair_bits += std::log2(static_cast<double>(v) + 1.0);
        }
        u64 need_bits = static_cast<u64>(0.52 * pair_bits) + 1024;
        // Неунитарный f: корень домножается на c_d^L (см. lc_scale_exp), т.е.
        // его размер растёт на L*log2(c_d) бит. Оценку надо увеличить, иначе
        // root_fits не выполнится и точность начнёт удваиваться впустую.
        {
            const u32 cd_u = static_cast<u32>(m_coeffs[static_cast<size_t>(d)].word(0));
            if (cd_u > 1)
                need_bits += static_cast<u64>(lc_scale_exp(pairs.size(), static_cast<size_t>(d))
                                              * std::log2(static_cast<double>(cd_u)))
                             + 64;
        }
        const size_t q_bits = static_cast<size_t>(std::bit_width(q - 1));
        auto digits_for_bits = [&](u64 bits) -> size_t {
            return static_cast<size_t>((bits + q_bits - 1) / q_bits) + 4;
        };

        // Арена NTT живёт на время compute_sqrt: пул потоков и буферы
        // переиспользуются между шагами Ньютона и гарантированно
        // освобождаются при выходе (включая ранний возврат по stop).
        NttArena ntt_arena;
        auto lift_root = [&](size_t K, std::vector<RadixQ> &f_out, std::vector<RadixQ> &prod_out,
                             std::vector<RadixQ> &sqrt_out) -> bool {
            // Моническая версия f нужна для арифметики в кольце по модулю q^K
            // (подъём Ньютона, умножение на f'^2). Само дерево произведений для
            // неунитарного f считается псевдоредукцией по исходным коэффициентам
            // f_raw — без плотного обратного c_d^{-1} mod q^K.
            const u32 lead_u32 = static_cast<u32>(m_coeffs[d].word(0));
            const bool non_monic = (lead_u32 != 1 && lead_u32 != 0);
            RadixQ inv_lead;
            if (non_monic)
                inv_lead = rq_inv_scalar(lead_u32, q, K, &ntt_arena);
            f_out.assign(d + 1, RadixQ(K, 0));
            for (size_t i = 0; i <= d; ++i) {
                RadixQ ci = rq_from_T(m_coeffs[i], q, K);
                if (coeff_neg(i))
                    ci = rq_sub(RadixQ(K, 0), ci, q, K);
                if (non_monic)
                    ci = rq_mul(ci, inv_lead, q, K, &ntt_arena);
                f_out[i] = std::move(ci);
            }
            f_out[d] = RadixQ(K, 0);
            f_out[d][0] = 1;

            // Исходные (немонические) коэффициенты f при c_d > 1. Их немного:
            // каждый коэффициент мал (несколько цифр по основанию q).
            std::vector<RadixQ> f_raw;
            if (non_monic) {
                const size_t q_digit_bits =
                    std::max<size_t>(1, static_cast<size_t>(std::bit_width(q - 1)));
                const size_t f_digits = (m_coeff_bits + q_digit_bits - 1) / q_digit_bits + 3;
                f_raw.resize(d);
                for (size_t j = 0; j < d; ++j)
                    f_raw[j] = rq_from_T(m_coeffs[j], q, f_digits);
            }

            std::vector<RadixQ> f_deriv_rq(d, RadixQ(K, 0));
            for (size_t i = 1; i <= d; ++i) {
                const RadixQ deg_rq = rq_from_signed(static_cast<i64>(i), q, K);
                RadixQ ci = rq_from_T(m_coeffs[i], q, K);
                if (coeff_neg(i))
                    ci = rq_sub(RadixQ(K, 0), ci, q, K);
                f_deriv_rq[i - 1] = rq_mul(ci, deg_rq, q, K, &ntt_arena);
            }
            if (stop_requested())
                return false;
            auto f_deriv_sq_rq =
                poly_mul_radix_q(f_deriv_rq, f_deriv_rq, f_out, q, K, d, &ntt_arena);
            if (stop_requested())
                return false;

            size_t pseudo_exp = 0;
            prod_out = build_product_tree(pairs, f_out, f_raw, q, K, non_monic, pseudo_exp,
                                          &ntt_arena);
            if (stop_requested())
                return false;
            for (auto &coeff : prod_out)
                coeff = rq_extend_sign(std::move(coeff), K, q);
            prod_out = poly_mul_radix_q(prod_out, f_deriv_sq_rq, f_out, q, K, d, &ntt_arena);
            if (stop_requested())
                return false;
            if (negate_prod) {
                const RadixQ zero_rq(K, 0);
                for (size_t i = 0; i < d; ++i)
                    prod_out[i] = rq_sub(zero_rq, prod_out[i], q, K);
            }
            // Неунитарный f: дерево дало c_d^{pseudo_exp} * prod(...), поэтому
            // до c_d^{2L} (см. lc_scale_exp) домножаем на c_d^{2L-pseudo_exp}
            // или на c_d^{-(pseudo_exp-2L)} mod q^K.
            if (non_monic) {
                const size_t lexp = lc_scale_exp(pairs.size(), static_cast<size_t>(d));
                const size_t two_l = 2 * lexp;
                RadixQ scale;
                if (two_l >= pseudo_exp) {
                    const size_t e = two_l - pseudo_exp;
                    if (e > 0)
                        scale = rq_pow_scalar(lead_u32, e, q, K, &ntt_arena);
                } else {
                    const size_t e = pseudo_exp - two_l;
                    const RadixQ cp = rq_pow_scalar(lead_u32, e, q, K, &ntt_arena);
                    scale = rq_inv_radix(cp, q, K, &ntt_arena);
                }
                if (!scale.empty()) {
                    for (size_t i = 0; i < d; ++i)
                        prod_out[i] = rq_mul(prod_out[i], scale, q, K, &ntt_arena);
                }
                if (stop_requested())
                    return false;
            }

            // Подъём Гензеля инкрементальным шагом Ньютона. S известно по
            // модулю q^cur_K; R = 1 - P*S^2 делится на q^cur_K, поэтому
            // поправка считается по «старшей половине» R и вдвое более
            // коротким умножением S * R_high:
            //   S_new = S + q^cur_K * (S * R_high / 2).
            // Раньше здесь выполнялось (3 - P*S^2)*S/2, т.е. на каждый
            // коэффициент приходилось ещё по одному полному умножению на
            // плотное 1/2, а f и P копировались на каждой итерации.
            size_t cur_K = 1;
            std::vector<RadixQ> S(d, RadixQ(1, 0));
            for (size_t i = 0; i < d; ++i)
                S[i][0] = inv_sqrt_q[i];
            const RadixQ one_rq(1, 1);
            const RadixQ zero_rq1(1, 0);

            while (cur_K < K) {
                const size_t next_K = std::min(cur_K * 2, K);
                const size_t hi_K = next_K - cur_K;
                // Выше cur_K цифры S произвольны: любой подъём годится для
                // Ньютона. Нули позволяют rq_mul обрезать длину по факту.
                for (auto &c : S)
                    c.resize(next_K, 0);

                // f_out и prod_out передаём как есть: rq_mul сам берёт
                // min(size, K) цифр, поэтому копии f_cur/prod_cur не нужны.
                auto S2 = poly_mul_radix_q(S, S, f_out, q, next_K, d, &ntt_arena);
                if (stop_requested())
                    return false;
                auto P_S2 = poly_mul_radix_q(prod_out, S2, f_out, q, next_K, d, &ntt_arena);
                if (stop_requested())
                    return false;

                // R = 1 - P*S^2 (mod q^next_K); берём только цифры начиная с
                // cur_K — младшие по построению нулевые.
                std::vector<RadixQ> r_high(d, RadixQ(hi_K, 0));
                for (size_t i = 0; i < d; ++i) {
                    RadixQ r = (i == 0) ? rq_sub(one_rq, P_S2[0], q, next_K)
                                        : rq_sub(zero_rq1, P_S2[i], q, next_K);
#ifndef NDEBUG
                    for (size_t j = 0; j < cur_K; ++j)
                        assert(r[j] == 0 && "Newton: младшие цифры R не нулевые");
#endif
                    for (size_t j = 0; j < hi_K; ++j)
                        r_high[i][j] = r[cur_K + j];
                }

                // delta = S * R_high / 2 (mod q^hi_K). S сейчас длины next_K,
                // но цифры выше cur_K нулевые, поэтому умножение идёт по
                // длине cur_K — вдвое короче прежнего.
                auto delta = poly_mul_radix_q(S, r_high, f_out, q, hi_K, d, &ntt_arena);
                if (stop_requested())
                    return false;
                for (size_t i = 0; i < d; ++i) {
                    // Деление на 2 по модулю q^hi_K (q нечётное): добавляем
                    // q^hi_K при нечётной младшей цифре и делим с переносом.
                    // Скалярное умножение на (q+1)/2 здесь не годится: это
                    // 1/2 только по модулю q, а не q^hi_K.
                    u32 carry = delta[i][0] & 1u;
                    delta[i][0] = static_cast<u32>((delta[i][0] + carry * q) / 2);
                    for (size_t j = 1; j < hi_K; ++j) {
                        const u32 ci = (delta[i][j] + carry) & 1u;
                        delta[i][j] = static_cast<u32>(
                            (static_cast<u64>(delta[i][j]) + static_cast<u64>(ci) * q - carry)
                            / 2);
                        carry = ci;
                    }
                    for (size_t j = 0; j < hi_K; ++j)
                        S[i][cur_K + j] = delta[i][j];
                }
                if (stop_requested())
                    return false;
                cur_K = next_K;
            }
            sqrt_out = poly_mul_radix_q(prod_out, S, f_out, q, K, d, &ntt_arena);
            return !stop_requested();
        };

        auto root_fits = [&](const std::vector<RadixQ> &c_rq, size_t K) {
            for (const auto &c : c_rq) {
                const u32 fill = (c.back() > q / 2) ? (q - 1) : 0;
                size_t free_digits = 0;
                while (free_digits < K && c[K - 1 - free_digits] == fill)
                    ++free_digits;
                if (free_digits < 3)
                    return false;
            }
            return true;
        };

        std::vector<RadixQ> f_full, prod_full, sqrt_rq;
        size_t target_K = digits_for_bits(need_bits);
        // Диагностика: принудительная точность подъёма (замер времени lift_root
        // при фиксированном K; на штатную работу не влияет).
        if (const char *ek = std::getenv("GNFS_SQRT_K"))
            target_K = static_cast<size_t>(std::strtoull(ek, nullptr, 10));
        bool root_ok = false;
        // Если корень не «сел» с первой попытки, запас точности наращиваем
        // умеренно: нечётная зависимость (не квадрат) отсекается дешевле — по
        // чётности QCB в driver. Десять шагов по 1.6 давали K до 38597 и
        // десятки секунд на заведомо бесполезный подъём.
        for (int attempt = 0; attempt < 4 && !root_ok; ++attempt) {
            if (stop_requested())
                return std::nullopt;
            const auto tl = std::chrono::steady_clock::now();
            if (!lift_root(target_K, f_full, prod_full, sqrt_rq))
                return std::nullopt; // остановка пользователем
            const double lift_s =
                std::chrono::duration<double>(std::chrono::steady_clock::now() - tl).count();
            root_ok = root_fits(sqrt_rq, target_K);
            if (std::getenv("GNFS_DBG_SQRT")) {
                // Сколько старших цифр каждого коэффициента уже «сидит» на
                // знаковом расширении: если элемент не целый, их будет 0-2.
                {
                    fprintf(stderr, "DBG sq fit:");
                    for (const auto &c : sqrt_rq) {
                        const u32 fill = (c.back() > q / 2) ? (q - 1) : 0;
                        size_t fd = 0;
                        while (fd < target_K && c[target_K - 1 - fd] == fill)
                            ++fd;
                        fprintf(stderr, " %zu", fd);
                    }
                    fprintf(stderr, "\n");
                }
                auto sq_full =
                    poly_mul_radix_q(sqrt_rq, sqrt_rq, f_full, q, target_K, d, &ntt_arena);
                bool ok_K = true;
                for (size_t i = 0; i < d && ok_K; ++i)
                    if (sq_full[i] != prod_full[i])
                        ok_K = false;
                std::fprintf(stderr,
                             "DBG sqrt: attempt=%d pairs=%zu need_bits=%llu K=%zu lift=%.2fs "
                             "sqrt^2==P:%s fits=%d\n",
                             attempt, pairs.size(), (unsigned long long)need_bits, target_K,
                             lift_s, ok_K ? "OK" : "BROKEN", static_cast<int>(root_ok));
            }
            if (!root_ok) {
                need_bits = static_cast<u64>(need_bits * 1.6);
                target_K = digits_for_bits(need_bits);
            }
        }
        if (!root_ok) {
            if (std::getenv("GNFS_DBG_SQRT"))
                std::fprintf(stderr, "DBG sqrt: root does not fit (K=%zu, need_bits=%llu)\n",
                             target_K, (unsigned long long)need_bits);
            return std::nullopt;
        }

        // Подстановка x = m.
        T Y(0);
        T m_pow(1);
        for (size_t i = 0; i < d; ++i) {
            if (stop_requested())
                return std::nullopt;
            const RadixQ &c_rq = sqrt_rq[i];
            const bool is_neg = (c_rq.back() > q / 2);
            const RadixQ abs_rq =
                is_neg ? rq_sub(RadixQ(target_K, 0), c_rq, q, target_K) : c_rq;
            T c_mod_n(0);
            for (int k = static_cast<int>(target_K) - 1; k >= 0; --k) {
                ::bignum::ops::mult_mod(c_mod_n, T(q), m_n);
                c_mod_n = c_mod_n + T(abs_rq[static_cast<size_t>(k)]);
                if (c_mod_n >= m_n)
                    c_mod_n = c_mod_n - m_n;
            }
            ::bignum::ops::mult_mod(c_mod_n, m_pow, m_n);
            if (!is_neg) {
                Y = Y + c_mod_n;
                if (Y >= m_n)
                    Y = Y - m_n;
            } else {
                Y = (Y >= c_mod_n) ? (Y - c_mod_n) : (m_n - (c_mod_n - Y));
            }
            ::bignum::ops::mult_mod(m_pow, m_m, m_n);
        }
        return Y;
    }

    std::vector<RadixQ> build_product_tree(const std::vector<std::pair<i64, u32>> &pairs,
                                           const std::vector<RadixQ> &f_rq,
                                           const std::vector<RadixQ> &f_raw, u32 q, size_t K,
                                           bool non_monic, size_t &pseudo_exp_out,
                                           NttArena *arena) const
    {
        const size_t d = static_cast<size_t>(m_d);
        const u32 cd = non_monic
                           ? static_cast<u32>(m_coeffs[static_cast<size_t>(m_d)].word(0))
                           : 1u;
        pseudo_exp_out = 0;
        const size_t q_bits = static_cast<size_t>(32 - std::countl_zero(q));
        const size_t reduce_extra =
            (d > 1 ? d - 1 : 1) * m_coeff_bits + 2 * static_cast<size_t>(std::bit_width(d)) + 2;
        auto digits_for_bits = [&](u64 bits) -> size_t {
            const u64 digits = (bits + q_bits - 1) / q_bits + 4;
            return static_cast<size_t>(std::min<u64>(K, digits));
        };
        auto extend_node = [&](const std::vector<RadixQ> &node, size_t k_out) {
            std::vector<RadixQ> out = node;
            for (auto &c : out)
                c = rq_extend_sign(std::move(c), k_out, q);
            return out;
        };
        // «Усажен» ли узел: у каждого коэффициента не меньше двух старших цифр
        // равны знаковому расширению. Только тогда rq_extend_sign перенесёт
        // узел на большую точность без искажения.
        auto fits = [&](const std::vector<RadixQ> &node, size_t k) {
            for (const auto &c : node) {
                const u32 fill = (c[k - 1] > q / 2) ? (q - 1) : 0;
                size_t free_digits = 0;
                while (free_digits < k && c[k - 1 - free_digits] == fill)
                    ++free_digits;
                if (free_digits < 2)
                    return false;
            }
            return true;
        };
        // Фактический размер узла в битах (по старшей значащей цифре).
        auto node_bit_size = [&](const std::vector<RadixQ> &node, size_t k) -> u64 {
            u64 best = 0;
            for (const auto &c : node) {
                const u32 fill = (c[k - 1] > q / 2) ? (q - 1) : 0;
                size_t sig = k;
                while (sig > 0 && c[sig - 1] == fill)
                    --sig;
                best = std::max<u64>(best, static_cast<u64>(sig) * q_bits);
            }
            return best;
        };

        std::vector<std::vector<RadixQ>> level;
        std::vector<u64> node_bits;
        std::vector<size_t> node_exp; // накопленная степень c_d (только non_monic)
        level.reserve(pairs.size());
        node_bits.reserve(pairs.size());
        node_exp.reserve(pairs.size());
        size_t leaf_no = 0;
        for (const auto &ab : pairs) {
            if ((leaf_no++ & 0xFF) == 0 && stop_requested())
                return std::vector<RadixQ>(d, RadixQ(1, 0));
            const u64 bits = binomial_bits(ab.first, ab.second);
            const size_t k_leaf = digits_for_bits(bits);
            std::vector<RadixQ> lin(d, RadixQ(k_leaf, 0));
            lin[0] = rq_from_signed(ab.first, q, k_leaf);
            lin[1] = rq_from_signed(-static_cast<i64>(ab.second), q, k_leaf);
            level.push_back(std::move(lin));
            node_bits.push_back(bits);
            node_exp.push_back(0);
        }
        // Узлы одного уровня независимы. Для средних уровней (много узлов,
        // k_lvl <= 32768) выгоднее Parallel_for по узлам с отдельной ареной на
        // поток (внутренние NTT идут в один поток), чем многопоточность внутри
        // каждого маленького NTT. Верхние уровни с малым числом узлов, наоборот,
        // считаются через основную арену с параллельными NTT.
        const u32 tree_nt =
            (arena && arena->pool.size() > 1) ? arena->pool.size() : 1;
        std::vector<std::unique_ptr<NttArena>> worker_arenas;
        bool can_node_parallel = tree_nt > 1;
        if (can_node_parallel && K > poly_ntt_threshold()) {
            const size_t max_ntt = ntt_next_pow2(2 * K);
            if (max_ntt <= (size_t{1} << 25)) {
                // Таблицы корней строим заранее: рабочие потоки только читают их.
                if (!ntt_mod1().ensure_tables(max_ntt)
                    || !ntt_mod2().ensure_tables(max_ntt)
                    || !ntt_mod3().ensure_tables(max_ntt))
                    return std::vector<RadixQ>(d, RadixQ(1, 0));
            } else {
                // Для гигантских K таблицы такого размера не строим заранее;
                // тогда узлы уровня считаем последовательно (ensure_tables
                // должен вызываться только из одного потока).
                can_node_parallel = false;
            }
        }
        if (can_node_parallel) {
            worker_arenas.reserve(tree_nt);
            for (u32 t = 0; t < tree_nt; ++t)
                worker_arenas.emplace_back(std::make_unique<NttArena>(1));
        }
        auto make_node = [&](size_t i, NttArena *wa, std::vector<RadixQ> &out_node,
                             u64 &out_bits, size_t &out_exp) -> bool {
            const u64 bits = node_bits[i] + node_bits[i + 1] + reduce_extra;
            // При псевдоредукции коэффициенты остаются малыми целыми:
            // точность растёт линейно, как у унитарного f. Эвристика bits
            // может чуть занижать рост, поэтому оставлен цикл удвоения с
            // проверкой фактического «усаживания».
            size_t k_lvl = digits_for_bits(bits);
            std::vector<RadixQ> node;
            size_t e_out = 0;
            for (;;) {
                if (stop_requested())
                    return false;
                auto lhs = extend_node(level[i], k_lvl);
                auto rhs = extend_node(level[i + 1], k_lvl);
                if (non_monic) {
                    size_t steps = 0;
                    node = poly_pseudo_mul_radix_q(lhs, rhs, f_raw, cd, q, k_lvl, d, steps, wa,
                                                   &m_neg);
                    e_out = node_exp[i] + node_exp[i + 1] + steps;
                } else {
                    node = poly_mul_radix_q(lhs, rhs, f_rq, q, k_lvl, d, wa);
                }
                if (stop_requested())
                    return false;
                if (k_lvl >= K || fits(node, k_lvl))
                    break;
                k_lvl = std::min(K, k_lvl * 2);
            }
            out_bits = node_bit_size(node, k_lvl) + reduce_extra;
            out_exp = e_out;
            out_node = std::move(node);
            return true;
        };

        while (level.size() > 1) {
            if (stop_requested())
                return std::vector<RadixQ>(d, RadixQ(1, 0)); // не используется
            const size_t pairs_in_level = level.size() / 2;
            const size_t next_count = (level.size() + 1) / 2;
            std::vector<std::vector<RadixQ>> next_level(next_count);
            std::vector<u64> next_bits(next_count, 0);
            std::vector<size_t> next_exp(next_count, 0);

            u64 max_bits_lvl = 0;
            for (size_t idx = 0; idx < pairs_in_level; ++idx)
                max_bits_lvl = std::max(max_bits_lvl, node_bits[idx * 2]
                                                          + node_bits[idx * 2 + 1]
                                                          + reduce_extra);
            const bool node_parallel = can_node_parallel && pairs_in_level * 4 >= tree_nt
                                       && digits_for_bits(max_bits_lvl) <= 100000;
            if (node_parallel) {
                const size_t active = std::min<size_t>(tree_nt, pairs_in_level);
                arena->pool.run([&](u32 t) {
                    if (t >= active)
                        return;
                    const size_t lo = pairs_in_level * t / active;
                    const size_t hi = pairs_in_level * (t + 1) / active;
                    NttArena &wa = *worker_arenas[t];
                    for (size_t idx = lo; idx < hi; ++idx) {
                        if (stop_requested())
                            return;
                        std::vector<RadixQ> node;
                        u64 bits = 0;
                        size_t exp = 0;
                        if (!make_node(idx * 2, &wa, node, bits, exp))
                            return;
                        next_level[idx] = std::move(node);
                        next_bits[idx] = bits;
                        next_exp[idx] = exp;
                    }
                });
                if (stop_requested())
                    return std::vector<RadixQ>(d, RadixQ(1, 0));
            } else {
                for (size_t idx = 0; idx < pairs_in_level; ++idx) {
                    if ((idx & 0x3F) == 0 && stop_requested())
                        return std::vector<RadixQ>(d, RadixQ(1, 0));
                    if (!make_node(idx * 2, arena, next_level[idx], next_bits[idx],
                                   next_exp[idx]))
                        return std::vector<RadixQ>(d, RadixQ(1, 0));
                }
            }
            if (level.size() & 1) {
                next_level[next_count - 1] = std::move(level.back());
                next_bits[next_count - 1] = node_bits.back();
                next_exp[next_count - 1] = node_exp.back();
            }
            level = std::move(next_level);
            node_bits = std::move(next_bits);
            node_exp = std::move(next_exp);
        }
        if (level.empty()) {
            std::vector<RadixQ> one(d, RadixQ(1, 0));
            one[0][0] = 1;
            return one;
        }
        pseudo_exp_out = node_exp[0];
        return level[0];
    }

    T m_n;
    PolyModel<T> m_model;
    int m_d = 5;
    std::vector<T> m_coeffs;
    std::vector<bool> m_neg;
    T m_m;
    T m_deriv_m;
    size_t m_coeff_bits = 0;
    std::vector<u32> m_p_bound;
    std::vector<u32> m_p_rat;
};

} // namespace bignum::gnfs
