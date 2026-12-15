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
// восстанавливается точным CRT в __int128: коэффициент свёртки < K·q² < 2^72,
// а произведение простых ~2^86, так что восстановление однозначно.
// Максимум преобразования — 2^24 (ограничен младшим простым); длиннее —
// откат на Карацубу.
struct NttMod
{
    u64 p = 0;   // простое p = odd·2^v + 1
    u32 v = 0;   // v = v2(p−1)
    u64 w = 0;   // первообразный корень порядка 2^v
};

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
    return out;
}

inline void ntt(std::vector<u64> &a, const NttMod &m, bool invert)
{
    const size_t n = a.size();
    const u64 p = m.p;
    for (size_t i = 1, j = 0; i < n; ++i) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1)
            j ^= bit;
        j ^= bit;
        if (i < j)
            std::swap(a[i], a[j]);
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        const u32 k = static_cast<u32>(std::countr_zero(len));
        u64 wl = ntt_pow(m.w, static_cast<u64>(1) << (m.v - k), p);
        if (invert)
            wl = ntt_pow(wl, p - 2, p);
        for (size_t i = 0; i < n; i += len) {
            u64 wn = 1;
            const size_t half = len >> 1;
            for (size_t j = 0; j < half; ++j) {
                const u64 u = a[i + j];
                const u64 t = ntt_mul(a[i + j + half], wn, p);
                a[i + j] = (u + t) % p;
                a[i + j + half] = (u + p - t) % p;
                wn = ntt_mul(wn, wl, p);
            }
        }
    }
    if (invert) {
        const u64 inv_n = ntt_pow(n, p - 2, p);
        for (auto &x : a)
            x = ntt_mul(x, inv_n, p);
    }
}

inline std::vector<u64> ntt_conv(const u64 *a, size_t na, const u64 *b, size_t nb,
                                 const NttMod &m)
{
    const size_t need = na + nb - 1;
    // Реакция на «Стоп» внутри подъёма Гензеля: возвращаем вектор правильного
    // размера (нули), чтобы не ломать индексацию у вызывающего. Результат всё
    // равно не будет использован: lift_root после каждого умножения проверяет
    // stop_requested() и возвращает отказ.
    if (stop_requested())
        return std::vector<u64>(need, 0);
    size_t n = 1;
    while (n < need)
        n <<= 1;
    // Рабочие буферы живут в thread_local: подъём Гензеля делает тысячи
    // умножений, и перевыделение двух векторов длины n каждый раз заметно.
    static thread_local std::vector<u64> fa, fb;
    fa.assign(n, 0);
    fb.assign(n, 0);
    for (size_t i = 0; i < na; ++i)
        fa[i] = a[i] % m.p;
    for (size_t i = 0; i < nb; ++i)
        fb[i] = b[i] % m.p;
    ntt(fa, m, false);
    ntt(fb, m, false);
    for (size_t i = 0; i < n; ++i)
        fa[i] = fa[i] * fb[i] % m.p;
    ntt(fa, m, true);
    fa.resize(need);
    return std::vector<u64>(fa.begin(), fa.end());
}

inline std::vector<__int128> conv_ntt(const u64 *a, size_t na, const u64 *b, size_t nb)
{
    static const NttMod m1 = make_ntt_mod(469762049);   // 7*2^26+1
    static const NttMod m2 = make_ntt_mod(167772161);   // 5*2^25+1
    // Раньше здесь было 1224736769 (73*2^24+1), что ограничивало длину
    // преобразования 2^24 (K до 8M цифр). 2281701377 = 17*2^27+1 поднимает
    // предел conv_ntt до 2^25 (его задаёт m2), т.е. K до 16M цифр.
    // Произведение трёх модулей ~2^87 по-прежнему больше любого коэффициента
    // свёртки, так что CRT остаётся точным.
    static const NttMod m3 = make_ntt_mod(2281701377);
    const size_t need = na + nb - 1;
    const auto r1 = ntt_conv(a, na, b, nb, m1);
    if (stop_requested())
        return std::vector<__int128>(need, 0);
    const auto r2 = ntt_conv(a, na, b, nb, m2);
    if (stop_requested())
        return std::vector<__int128>(need, 0);
    const auto r3 = ntt_conv(a, na, b, nb, m3);
    if (stop_requested())
        return std::vector<__int128>(need, 0);
    // CRT (Гарнер) в точное __int128; произведение простых ~2^86 > максимума
    // коэффициента свёртки.
    const u64 inv_p1_mod_p2 = ntt_pow(m1.p % m2.p, m2.p - 2, m2.p);
    const u64 p1p2_mod_p3 = (m1.p % m3.p) * (m2.p % m3.p) % m3.p;
    const u64 inv_p1p2_mod_p3 = ntt_pow(p1p2_mod_p3, m3.p - 2, m3.p);
    const __int128 p1 = m1.p;
    const __int128 p1p2 = (__int128)m1.p * m2.p;
    std::vector<__int128> out(need);
    for (size_t i = 0; i < need; ++i) {
        const u64 t2 = ((r2[i] + m2.p - r1[i] % m2.p) % m2.p) * inv_p1_mod_p2 % m2.p;
        const __int128 c12 = p1 * t2 + r1[i];
        const u64 c12_mod_p3 = static_cast<u64>(c12 % m3.p);
        const u64 t3 = ((r3[i] + m3.p - c12_mod_p3) % m3.p) * inv_p1p2_mod_p3 % m3.p;
        out[i] = c12 + p1p2 * t3;
    }
    return out;
}

inline RadixQ rq_mul(const RadixQ &a, const RadixQ &b, u32 q, size_t K)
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
            const u64 ai = a[i];
            if (ai == 0)
                continue;
            const size_t max_j = std::min(b_len, K - i);
            for (size_t j = 0; j < max_j; ++j)
                acc[i + j] += ai * b[j];
        }
        u64 carry = 0;
        for (size_t i = 0; i < K; ++i) {
            const u64 cur = acc[i] + carry;
            res[i] = static_cast<u32>(cur % q);
            carry = cur / q;
        }
        return res;
    }
    std::vector<u64> av(a_len), bv(b_len);
    for (size_t i = 0; i < a_len; ++i)
        av[i] = a[i];
    for (size_t i = 0; i < b_len; ++i)
        bv[i] = b[i];
    const size_t need = a_len + b_len - 1;
    size_t ntt_len = 1;
    while (ntt_len < need)
        ntt_len <<= 1;
    // NTT выгоднее Карацубы примерно с K ~ 60k (выше — за счёт O(K log K));
    // ниже порога Карацуба дешевле по константе. Порог можно понизить через
    // GNFS_NTT_MIN (для проверки/замеров).
    static const size_t k_ntt_min = [] {
        if (const char *s = std::getenv("GNFS_NTT_MIN"))
            return static_cast<size_t>(std::strtoull(s, nullptr, 10));
        return size_t{110000};
    }();
    // Предел длины NTT задан наименьшей 2-адичностью из трёх модулей
    // (m2 = 5*2^25+1), поэтому 2^25: K до 16M цифр.
    const bool use_ntt = need > k_ntt_min && ntt_len <= (size_t{1} << 25);
    const std::vector<__int128> conv =
        use_ntt ? conv_ntt(av.data(), a_len, bv.data(), b_len)
                : conv_fast(av.data(), a_len, bv.data(), b_len);
    __int128 carry = 0;
    const __int128 qq = q;
    for (size_t i = 0; i < K; ++i) {
        __int128 cur = carry + (i < conv.size() ? conv[i] : 0);
        const __int128 rem = cur % qq;
        res[i] = static_cast<u32>(rem);
        carry = (cur - rem) / qq;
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
    for (size_t i = 0; i < K; ++i) {
        const u64 t = (i < a.size() ? static_cast<u64>(a[i]) * c : 0) + carry;
        r[i] = static_cast<u32>(t % q);
        carry = t / q;
    }
    return r;
}

// Возведение скаляра в степень по модулю q^K (двоичное): нужно для множителя
// c_d^{2L}, который убирает знаменатели у корня при неунитарном f.
inline RadixQ rq_pow_scalar(u32 a, size_t e, u32 q, size_t K)
{
    RadixQ base(K, 0);
    base[0] = a % q;
    RadixQ res(K, 0);
    res[0] = 1 % q;
    while (e > 0) {
        if (e & 1u)
            res = rq_mul(res, base, q, K);
        e >>= 1;
        if (e > 0)
            base = rq_mul(base, base, q, K);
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
inline RadixQ rq_inv_scalar(u32 a, u32 q, size_t K)
{
    RadixQ x(1, static_cast<u32>(inv_mod64(a % q, q)));
    size_t cur = 1;
    while (cur < K) {
        const size_t nk = std::min(cur * 2, K);
        x.resize(nk, 0);
        const RadixQ ax = rq_mul_scalar(x, a, q, nk);
        RadixQ two(nk, 0);
        two[0] = 2;
        const RadixQ t = rq_sub(two, ax, q, nk);
        x = rq_mul(x, t, q, nk);
        cur = nk;
    }
    return x;
}

inline std::vector<RadixQ> poly_mul_radix_q(const std::vector<RadixQ> &A,
                                            const std::vector<RadixQ> &B,
                                            const std::vector<RadixQ> &f_rq, u32 q, size_t K,
                                            size_t d)
{
    std::vector<RadixQ> prod(2 * d - 1, RadixQ(K, 0));
    for (size_t i = 0; i < d; ++i) {
        if (stop_requested())
            break; // значения не нужны: lift_root сразу вернёт отказ
        for (size_t j = 0; j < d; ++j) {
            const RadixQ term = rq_mul(A[i], B[j], q, K);
            prod[i + j] = rq_add(prod[i + j], term, q, K);
        }
    }
    for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
        if (stop_requested())
            break;
        const RadixQ &lead = prod[static_cast<size_t>(i)];
        for (size_t j = 0; j < d; ++j) {
            const RadixQ sub = rq_mul(lead, f_rq[j], q, K);
            prod[static_cast<size_t>(i) - d + j] =
                rq_sub(prod[static_cast<size_t>(i) - d + j], sub, q, K);
        }
    }
    prod.resize(d);
    return prod;
}

inline bool rq_is_zero(const RadixQ &a)
{
    for (u32 x : a)
        if (x != 0)
            return false;
    return true;
}

inline RadixQ rq_pow_rq(RadixQ base, size_t e, u32 q, size_t K)
{
    RadixQ res(K, 0);
    res[0] = 1 % q;
    while (e > 0) {
        if (e & 1u)
            res = rq_mul(res, base, q, K);
        e >>= 1;
        if (e > 0)
            base = rq_mul(base, base, q, K);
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
                                                   size_t &steps_out)
{
    steps_out = 0;
    std::vector<RadixQ> prod(2 * d - 1, RadixQ(k_lvl, 0));
    for (size_t i = 0; i < d; ++i) {
        if (stop_requested())
            break;
        if (rq_is_zero(A[i]))
            continue;
        for (size_t j = 0; j < d; ++j) {
            if (rq_is_zero(B[j]))
                continue;
            const RadixQ term = rq_mul(A[i], B[j], q, k_lvl);
            prod[i + j] = rq_add(prod[i + j], term, q, k_lvl);
        }
    }
    for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
        if (stop_requested())
            break;
        const size_t ii = static_cast<size_t>(i);
        if (rq_is_zero(prod[ii]))
            continue;
        // Сохраняем старший коэффициент ДО умножения на c_d.
        RadixQ lead = prod[ii];
        for (size_t t = 0; t <= ii; ++t)
            prod[t] = rq_mul_scalar(prod[t], cd, q, k_lvl);
        // Вычитаем lead * x^{i-d} * f(x); член j = d даёт c_d*lead в
        // степени i, который сокращается ровно в ноль.
        for (size_t j = 0; j < d; ++j) {
            if (rq_is_zero(f_raw[j]))
                continue;
            const RadixQ sub = rq_mul(lead, f_raw[j], q, k_lvl);
            prod[ii - d + j] = rq_sub(prod[ii - d + j], sub, q, k_lvl);
        }
        prod[ii] = RadixQ(k_lvl, 0);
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
        m_m = model.m;
        // f'(m) mod N
        T deriv(0);
        T m_pow(1);
        for (int i = 1; i <= m_d; ++i) {
            T term = ::bignum::ops::div_r(m_coeffs[static_cast<size_t>(i)], m_n);
            ::bignum::ops::mult_mod(term, T(static_cast<u64>(i)), m_n);
            ::bignum::ops::mult_mod(term, m_pow, m_n);
            deriv = deriv + term;
            if (deriv >= m_n)
                deriv = deriv - m_n;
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
                f_mod_q[i] = ::bignum::ops::rem_u32(m_coeffs[i], cand);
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
                (1ULL * i * ::bignum::ops::rem_u32(m_coeffs[i], q)) % q);
        std::vector<u32> prod_q = poly_mul_mod_q(f_deriv_q, f_deriv_q, f_mod_q, q);
        for (const auto &ab : pairs) {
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
                inv_lead = rq_inv_scalar(lead_u32, q, K);
            f_out.assign(d + 1, RadixQ(K, 0));
            for (size_t i = 0; i <= d; ++i) {
                RadixQ ci = rq_from_T(m_coeffs[i], q, K);
                if (non_monic)
                    ci = rq_mul(ci, inv_lead, q, K);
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
                const RadixQ ci = rq_from_T(m_coeffs[i], q, K);
                f_deriv_rq[i - 1] = rq_mul(ci, deg_rq, q, K);
            }
            if (stop_requested())
                return false;
            auto f_deriv_sq_rq = poly_mul_radix_q(f_deriv_rq, f_deriv_rq, f_out, q, K, d);

            size_t pseudo_exp = 0;
            prod_out = build_product_tree(pairs, f_out, f_raw, q, K, non_monic, pseudo_exp);
            if (stop_requested())
                return false;
            for (auto &coeff : prod_out)
                coeff = rq_extend_sign(std::move(coeff), K, q);
            prod_out = poly_mul_radix_q(prod_out, f_deriv_sq_rq, f_out, q, K, d);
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
                        scale = rq_pow_scalar(lead_u32, e, q, K);
                } else {
                    const size_t e = pseudo_exp - two_l;
                    RadixQ inv = rq_inv_scalar(lead_u32, q, K);
                    scale = rq_pow_rq(std::move(inv), e, q, K);
                }
                if (!scale.empty()) {
                    for (size_t i = 0; i < d; ++i)
                        prod_out[i] = rq_mul(prod_out[i], scale, q, K);
                }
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
                auto S2 = poly_mul_radix_q(S, S, f_out, q, next_K, d);
                auto P_S2 = poly_mul_radix_q(prod_out, S2, f_out, q, next_K, d);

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
                auto delta = poly_mul_radix_q(S, r_high, f_out, q, hi_K, d);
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
            sqrt_out = poly_mul_radix_q(prod_out, S, f_out, q, K, d);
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
                auto sq_full = poly_mul_radix_q(sqrt_rq, sqrt_rq, f_full, q, target_K, d);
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
                                           bool non_monic, size_t &pseudo_exp_out) const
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
        for (const auto &ab : pairs) {
            const u64 bits = binomial_bits(ab.first, ab.second);
            const size_t k_leaf = digits_for_bits(bits);
            std::vector<RadixQ> lin(d, RadixQ(k_leaf, 0));
            lin[0] = rq_from_signed(ab.first, q, k_leaf);
            lin[1] = rq_from_signed(-static_cast<i64>(ab.second), q, k_leaf);
            level.push_back(std::move(lin));
            node_bits.push_back(bits);
            node_exp.push_back(0);
        }
        while (level.size() > 1) {
            if (stop_requested())
                return std::vector<RadixQ>(d, RadixQ(1, 0)); // не используется
            std::vector<std::vector<RadixQ>> next_level;
            std::vector<u64> next_bits;
            std::vector<size_t> next_exp;
            next_level.reserve((level.size() + 1) / 2);
            next_bits.reserve((level.size() + 1) / 2);
            next_exp.reserve((level.size() + 1) / 2);
            for (size_t i = 0; i + 1 < level.size(); i += 2) {
                const u64 bits = node_bits[i] + node_bits[i + 1] + reduce_extra;
                // При псевдоредукции коэффициенты остаются малыми целыми:
                // точность растёт линейно, как у унитарного f. Эвристика bits
                // может чуть занижать рост, поэтому оставлен цикл удвоения с
                // проверкой фактического «усаживания».
                size_t k_lvl = digits_for_bits(bits);
                std::vector<RadixQ> node;
                size_t e_out = 0;
                for (;;) {
                    auto lhs = extend_node(level[i], k_lvl);
                    auto rhs = extend_node(level[i + 1], k_lvl);
                    if (non_monic) {
                        size_t steps = 0;
                        node = poly_pseudo_mul_radix_q(lhs, rhs, f_raw, cd, q, k_lvl, d, steps);
                        e_out = node_exp[i] + node_exp[i + 1] + steps;
                    } else {
                        node = poly_mul_radix_q(lhs, rhs, f_rq, q, k_lvl, d);
                    }
                    if (k_lvl >= K || fits(node, k_lvl))
                        break;
                    k_lvl = std::min(K, k_lvl * 2);
                }
                next_bits.push_back(node_bit_size(node, k_lvl) + reduce_extra);
                next_exp.push_back(e_out);
                next_level.push_back(std::move(node));
            }
            if (level.size() & 1) {
                next_level.push_back(std::move(level.back()));
                next_bits.push_back(node_bits.back());
                next_exp.push_back(node_exp.back());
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
    T m_m;
    T m_deriv_m;
    size_t m_coeff_bits = 0;
    std::vector<u32> m_p_bound;
    std::vector<u32> m_p_rat;
};

} // namespace bignum::gnfs
