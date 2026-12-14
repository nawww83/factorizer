#pragma once

// ---------------------------------------------------------------------------
// gnfs/sieve.hpp — линейное решето GNFS по (a,b), 2 больших простых на сторону.
//
// Проход 1: байтовые логи обеих сторон (сколько бит нормы покрыто простыми
//           факторной базы) — это дешевле, чем пробное деление по всей базе.
// Проход 2: для «горячих» позиций (логи выше порога) собирается точный список
//           делящих простых базы; делятся только они, а остаток проверяется
//           на 1..2 больших простых.
//
// Нормы считаются в фиксированной ширине: рациональная |a - b*m| помещается в
// 128 бит, алгебраическая F(a,b) — в 256 бит при N <= ~400 бит. Это на два
// порядка дешевле, чем UInt<512> на каждую позицию.
// ---------------------------------------------------------------------------

#include "relation.hpp"

namespace bignum::gnfs {

// --- 256-битное беззнаковое с операциями «умножить на u64» и «разделить на
// --- u32»: ровно то, что нужно для F(a,b) и его кофактора. -----------------
struct U256
{
    u64 w[4]{0, 0, 0, 0};

    U256() = default;
    explicit U256(u64 v) { w[0] = v; }

    template <typename T>
    static U256 from_low(const T &v)
    {
        U256 r;
        constexpr u32 n = (T::WORDS < 4) ? T::WORDS : 4;
        for (u32 i = 0; i < n; ++i)
            r.w[i] = v.w[i];
        return r;
    }

    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }

    void mul_u64(u64 m)
    {
        unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            const unsigned __int128 cur = static_cast<unsigned __int128>(w[i]) * m + carry;
            w[i] = static_cast<u64>(cur);
            carry = cur >> 64;
        }
    }

    void add(const U256 &o)
    {
        unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            const unsigned __int128 cur =
                static_cast<unsigned __int128>(w[i]) + o.w[i] + carry;
            w[i] = static_cast<u64>(cur);
            carry = cur >> 64;
        }
    }

    // Предполагается *this >= o.
    void sub(const U256 &o)
    {
        u64 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            const u64 a = w[i];
            const u64 b = o.w[i];
            const u64 d1 = a - b;
            const u64 b1 = (a < b) ? 1 : 0;
            const u64 d2 = d1 - borrow;
            const u64 b2 = (d1 < borrow) ? 1 : 0;
            w[i] = d2;
            borrow = b1 | b2;
        }
    }

    bool operator>=(const U256 &o) const
    {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != o.w[i])
                return w[i] > o.w[i];
        }
        return true;
    }

    bool fits_u64() const { return (w[1] | w[2] | w[3]) == 0; }
    u64 low64() const { return w[0]; }

    u32 bit_width() const
    {
        for (int i = 3; i >= 0; --i)
            if (w[i] != 0)
                return static_cast<u32>(i) * 64 + static_cast<u32>(std::bit_width(w[i]));
        return 0;
    }

    void mul_small(u32 m)
    {
        u64 carry = 0;
        for (int i = 0; i < 4; ++i) {
            const unsigned __int128 cur =
                static_cast<unsigned __int128>(w[i]) * m + carry;
            w[i] = static_cast<u64>(cur);
            carry = static_cast<u64>(cur >> 64);
        }
    }

    // Деление на u32 на месте; возвращает остаток.
    u32 div_u32(u32 p)
    {
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            const unsigned __int128 cur = (static_cast<unsigned __int128>(rem) << 64) | w[i];
            w[i] = static_cast<u64>(cur / p);
            rem = static_cast<u64>(cur % p);
        }
        return static_cast<u32>(rem);
    }

    // Делит на p, только если p делит значение (иначе значение не меняется).
    bool try_div_u32(u32 p)
    {
        U256 q;
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            const unsigned __int128 cur = (static_cast<unsigned __int128>(rem) << 64) | w[i];
            q.w[i] = static_cast<u64>(cur / p);
            rem = static_cast<u64>(cur % p);
        }
        if (rem != 0)
            return false;
        *this = q;
        return true;
    }

    // Остаток по модулю u32 без изменения значения.
    u32 rem_u32(u32 p) const
    {
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            const unsigned __int128 cur = (static_cast<unsigned __int128>(rem) << 64) | w[i];
            rem = static_cast<u64>(cur % p);
        }
        return static_cast<u32>(rem);
    }
};

template <typename T>
class GnfsSieve
{
public:
    GnfsSieve(const T &n, const PolyModel<T> &model, const GnfsParams &params,
              const FactorBase &fb)
        : m_n(n), m_model(model), m_params(params), m_fb(fb), m_d(model.d)
    {
        m_ld_coeffs.resize(model.coeffs.size());
        for (size_t i = 0; i < model.coeffs.size(); ++i)
            m_ld_coeffs[i] = to_long_double_u(model.coeffs[i]);
        m_ld_m = to_long_double_u(model.m);
        m_log2_m = std::log2(static_cast<double>(m_ld_m));

        m_rat_m_mod.resize(fb.rat.size());
        for (size_t i = 0; i < fb.rat.size(); ++i)
            m_rat_m_mod[i] = static_cast<u32>(::bignum::ops::rem_u32(model.m, fb.rat[i].p));

        m_coeff_u256.resize(model.coeffs.size());
        for (size_t i = 0; i < model.coeffs.size(); ++i)
            m_coeff_u256[i] = U256::from_low(model.coeffs[i]);

        m_m_u64_fits = model.m.fits_u64();
        m_m_u64 = m_m_u64_fits ? model.m.to_u64() : 0;
        m_m_shift = model.m.bit_width();
        m_lp_rat2 = static_cast<u64>(params.lp_rat) * params.lp_rat;
        m_lp_alg2 = static_cast<u64>(params.lp_alg) * params.lp_alg;
        m_rat_bound = params.bound_rat;
        m_alg_bound = params.bound_alg;
        m_a_bits = static_cast<u32>(std::bit_width(params.sieve_A));
    }

    std::vector<Relation> run(size_t target_rows, u32 max_b,
                              std::function<void(const std::string &)> status_cb,
                              u32 start_b = 1)
    {
        m_target = target_rows;
        m_max_b = max_b;
        m_b_counter.store(start_b);
        m_status_cb = status_cb;
        m_start = std::chrono::steady_clock::now();
        m_last_status = m_start;
        m_done.store(false);

        const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());
        std::vector<std::thread> workers;
        workers.reserve(nthreads);
        for (u32 t = 0; t < nthreads; ++t) {
            workers.emplace_back([this, t]() {
                ::bignum::cpu::pin_current_thread(t);
                worker();
            });
        }
        for (auto &w : workers)
            if (w.joinable())
                w.join();

        std::lock_guard<std::mutex> lock(m_mutex);
        std::vector<Relation> out;
        out.swap(m_relations);
        return out;
    }

    u32 last_b() const { return m_last_b.load(); }
    u64 stat_hot() const { return m_stat_hot.load(); }
    u64 stat_accepted() const { return m_stat_accepted.load(); }

private:
    const T &m_n;
    const PolyModel<T> &m_model;
    const GnfsParams &m_params;
    const FactorBase &m_fb;
    int m_d = 5;

    std::vector<long double> m_ld_coeffs;
    std::vector<U256> m_coeff_u256;
    long double m_ld_m = 0.0L;
    double m_log2_m = 0.0;
    std::vector<u32> m_rat_m_mod;
    bool m_m_u64_fits = false;
    u64 m_m_u64 = 0;
    u32 m_m_shift = 0;
    u32 m_a_bits = 0;
    u64 m_lp_rat2 = 0;
    u64 m_lp_alg2 = 0;
    u64 m_rat_bound = 1;   // верхняя граница простых РФБ
    u64 m_alg_bound = 1;   // верхняя граница простых АФБ

    size_t m_target = 0;
    u32 m_max_b = 1;
    std::atomic<u64> m_b_counter{1};
    std::atomic<u32> m_last_b{0};
    std::atomic<bool> m_done{false};

    std::mutex m_mutex;
    std::vector<Relation> m_relations;
    std::unordered_set<u64> m_seen;

    std::function<void(const std::string &)> m_status_cb;
    std::chrono::steady_clock::time_point m_start;
    std::chrono::steady_clock::time_point m_last_status;

    std::atomic<u64> m_stat_hot{0};
    std::atomic<u64> m_stat_accepted{0};
    u64 m_last_have = 0;
    u32 m_last_b_stat = 0;
    u32 m_slow_windows = 0;

    // --- пороги по логам ----------------------------------------------------

    void eval_alg_ld(i64 a, u32 b, long double &val) const
    {
        const int d = m_d;
        const long double x = static_cast<long double>(a) / static_cast<long double>(b);
        long double f = m_ld_coeffs[static_cast<size_t>(d)];
        for (int i = d - 1; i >= 0; --i)
            f = f * x + m_ld_coeffs[static_cast<size_t>(i)];
        long double bd = 1.0L;
        for (int i = 0; i < d; ++i)
            bd *= static_cast<long double>(b);
        val = f * bd;
    }

    // Порог в фиксированной точке (единица — 1/256 бита). Позиция «горячая»,
    // если накопленный лог покрывает норму за вычетом двух больших простых с
    // небольшим запасом kSlackBits (логи в таблице точные, поэтому запас нужен
    // только на округление, на кратности за пределами окна и на разброс |F|
    // внутри блока).
    static constexpr int kSlackBits = 3;

    int alg_threshold(i64 a, u32 b) const
    {
        long double v = 0.0L;
        eval_alg_ld(a, b, v);
        const double lp2 = 2.0 * std::log2(static_cast<double>(m_params.lp_alg));
        const double lg = std::log2(static_cast<double>(std::fabs(v)) + 1.0L);
        const int th = static_cast<int>(std::lround(
            (lg - lp2 - static_cast<double>(kSlackBits)) * static_cast<double>(kLogScale)));
        return std::max(0, th);
    }

    int rat_threshold(u32 b) const
    {
        const double lp2 = 2.0 * std::log2(static_cast<double>(m_params.lp_rat));
        const double lg = m_log2_m + std::log2(static_cast<double>(b));
        const int th = static_cast<int>(std::lround(
            (lg - lp2 - static_cast<double>(kSlackBits)) * static_cast<double>(kLogScale)));
        return std::max(0, th);
    }

    // --- кофактор -----------------------------------------------------------

    // Остаток <= lp^2: годятся только 1 или 2 простых не больше lp.
    //
    // Важное наблюдение, позволяющее обойтись без проверок на простоту:
    // остаток уже разделён на все простые факторной базы, поэтому все его
    // простые делители больше fb_bound. Если fb_bound^2 > lp, то
    //   * rem <= lp   => rem — простое (иначе у него был бы делитель <= sqrt(lp)
    //     < fb_bound, который уже вычеркнут);
    //   * p, q <= lp  => каждое из них простое по той же причине.
    // Поэтому полная проверка Миллера-Рабина нужна только когда
    // fb_bound^2 <= lp (у нас не бывает) или для страховки в отладочном пути.
    bool cofactor_fast_path(u64 lp, u64 fb_bound) const
    {
        return fb_bound * fb_bound > lp;
    }

    bool finish_cofactor(u64 rem, u64 lp, u64 fb_bound,
                         std::vector<std::pair<u32, u16>> &out) const
    {
        out.clear();
        if (rem <= 1)
            return rem == 1;
        if (lp > 0x7FFFFFFFull)
            lp = 0x7FFFFFFFull;
        const u64 lp2 = lp * lp;
        if (rem > lp2)
            return false;
        const bool fast = cofactor_fast_path(lp, fb_bound);
        if (rem <= lp) {
            if (!fast && !is_prime64(rem))
                return false;
            out.push_back({static_cast<u32>(rem), 1});
            return true;
        }
        // rem > lp: простое не годится (его значение больше lp).
        if (is_probable_prime2(rem))
            return false;
        const u64 p = brent_split64(rem);
        if (p == 0 || p == 1 || p == rem)
            return false;
        const u64 q = rem / p;
        if (p > lp || q > lp)
            return false;
        if (!fast && (!is_prime64(p) || !is_prime64(q)))
            return false;
        const u32 lo = static_cast<u32>(std::min(p, q));
        const u32 hi = static_cast<u32>(std::max(p, q));
        if (lo == hi)
            out.push_back({lo, 2});
        else {
            out.push_back({lo, 1});
            out.push_back({hi, 1});
        }
        return true;
    }

    bool finish_alg_cofactor(u64 rem, u64 lp, u64 fb_bound, i64 a, u32 b,
                             std::vector<std::pair<u64, u16>> &out) const
    {
        out.clear();
        std::vector<std::pair<u32, u16>> plain;
        if (!finish_cofactor(rem, lp, fb_bound, plain))
            return false;
        const u64 a_mod_q_base = static_cast<u64>(a < 0 ? -static_cast<u64>(a) : static_cast<u64>(a));
        for (const auto &e : plain) {
            const u32 q = e.first;
            const u32 bb = b % q;
            if (bb == 0)
                return false; // q | b: тогда q | a, пары с gcd>1 отбрасываются выше
            u64 am = a_mod_q_base % q;
            if (a < 0 && am != 0)
                am = q - am;
            const u32 inv = static_cast<u32>(inv_mod64(bb, q));
            const u32 s = static_cast<u32>(am * inv % q);
            out.push_back({alg_lp_key(q, s), e.second});
        }
        std::sort(out.begin(), out.end(),
                  [](const auto &x, const auto &y) { return x.first < y.first; });
        return true;
    }

    // --- нормы --------------------------------------------------------------

    bool rational_norm(i64 a, u32 b, unsigned __int128 &out, bool &neg) const
    {
        if (!m_m_u64_fits)
            return false;
        const u32 bm_bits = m_m_shift + static_cast<u32>(std::bit_width(static_cast<u64>(b)));
        if (bm_bits + 1 >= 126)
            return false;
        const unsigned __int128 bm = static_cast<unsigned __int128>(m_m_u64) * b;
        const __int128 diff = static_cast<__int128>(a) - static_cast<__int128>(bm);
        if (diff == 0)
            return false;
        neg = (diff < 0);
        out = static_cast<unsigned __int128>(neg ? -diff : diff);
        return true;
    }

    void prepare_weights(u32 b, std::vector<U256> &w) const
    {
        const int d = m_d;
        w.assign(static_cast<size_t>(d) + 1, U256(1));
        for (int i = 0; i <= d; ++i) {
            U256 v = m_coeff_u256[static_cast<size_t>(i)];
            for (int k = 0; k < d - i; ++k)
                v.mul_small(b);
            w[static_cast<size_t>(i)] = v;
        }
    }

    // |F(a,b)| в U256 при m_w[i] = c_i b^(d-i).
    bool algebraic_norm(i64 a, const std::vector<U256> &w, U256 &out256, bool &neg) const
    {
        const int d = m_d;
        const u64 ua = static_cast<u64>(a < 0 ? -a : a);
        const u64 y = ua * ua;
        U256 even, odd;
        {
            const int J = d / 2;
            even = w[static_cast<size_t>(2 * J)];
            for (int j = J - 1; j >= 0; --j) {
                even.mul_u64(y);
                even.add(w[static_cast<size_t>(2 * j)]);
            }
        }
        if (d >= 1) {
            const int Jo = (d - 1) / 2;
            odd = w[static_cast<size_t>(2 * Jo + 1)];
            for (int j = Jo - 1; j >= 0; --j) {
                odd.mul_u64(y);
                odd.add(w[static_cast<size_t>(2 * j + 1)]);
            }
            odd.mul_u64(ua);
        }
        if (a < 0) {
            // Нечётные степени a отрицательны: |F| = even - odd.
            if (even >= odd) {
                neg = false;
                out256 = even;
                out256.sub(odd);
            } else {
                neg = true;
                out256 = odd;
                out256.sub(even);
            }
        } else {
            // Все степени положительны: F = even + odd.
            neg = false;
            out256 = even;
            out256.add(odd);
        }
        return !out256.is_zero();
    }

    // --- сборка одного соотношения ------------------------------------------

    bool make_relation(i64 a, u32 b, const std::vector<U256> &w,
                       const std::vector<u32> &rat_hits,
                       const std::vector<u32> &alg_hits, Relation &out) const
    {
        out = Relation{};

        // --- рациональная сторона: |a - b*m| ---
        unsigned __int128 rrem = 0;
        bool rat_neg = false;
        if (!rational_norm(a, b, rrem, rat_neg))
            return false;
        for (u32 idx : rat_hits) {
            const u32 p = m_fb.rat[idx].p;
            u16 cnt = 0;
            while ((rrem % p) == 0) {
                rrem /= p;
                ++cnt;
                if (cnt > 64)
                    break;
            }
            if (cnt) {
                out.rat_idx.push_back(idx);
                out.rat_pow.push_back(cnt);
            }
        }
        if ((rrem >> 64) != 0)
            return false; // остаток заведомо больше lp^2
        if (!finish_cofactor(static_cast<u64>(rrem), m_params.lp_rat, m_rat_bound,
                             out.lp_rat))
            return false;

        // --- алгебраическая сторона: |F(a,b)| ---
        U256 rem256;
        bool alg_neg = false;
        if (!algebraic_norm(a, w, rem256, alg_neg))
            return false;
        for (u32 idx : alg_hits) {
            const u32 p = m_fb.alg[idx].p;
            u16 cnt = 0;
            while (cnt < 64 && rem256.try_div_u32(p))
                ++cnt;
            if (cnt) {
                out.alg_idx.push_back(idx);
                out.alg_pow.push_back(cnt);
            }
        }
        if (!rem256.fits_u64())
            return false; // остаток заведомо больше lp^2
        if (!finish_alg_cofactor(rem256.low64(), m_params.lp_alg, m_alg_bound, a, b,
                                 out.lp_alg))
            return false;

        out.ab.push_back({a, b});
        out.rat_neg = rat_neg;
        out.alg_neg = alg_neg;
        return true;
    }

    void report_status(u32 b)
    {
        if (!m_status_cb)
            return;
        std::lock_guard<std::mutex> lock(m_mutex);
        const auto now = std::chrono::steady_clock::now();
        if (now - m_last_status < std::chrono::milliseconds(800))
            return;
        m_last_status = now;
        const double secs = std::chrono::duration<double>(now - m_start).count();
        const size_t have = m_relations.size();

        // Признак исчерпания области: удельный выход соотношений на единицу b
        // упал почти до нуля. Иначе решето будет перебирать b до жёсткого
        // предела, тратя время впустую.
        if (b > m_last_b_stat) {
            const double dr = static_cast<double>(have - m_last_have)
                              / static_cast<double>(b - m_last_b_stat);
            if (dr < 0.02)
                ++m_slow_windows;
            else
                m_slow_windows = 0;
            m_last_have = have;
            m_last_b_stat = b;
            if (m_slow_windows >= 10)
                m_done.store(true, std::memory_order_relaxed);
        }
        const double rate = (secs > 0.5) ? static_cast<double>(have) / secs : 0.0;
        m_status_cb("GNFS: решето: " + std::to_string(have) + " / "
                    + std::to_string(m_target) + " соотношений, b=" + std::to_string(b) + ", "
                    + std::to_string(static_cast<u64>(rate)) + " строк/с, горячих "
                    + std::to_string(m_stat_hot.load()) + ", принято "
                    + std::to_string(m_stat_accepted.load()));
    }

    void worker()
    {
        const u32 A = m_params.sieve_A;
        const u32 W = 2 * A + 1;
        std::vector<u16> ratv(W), algv(W);
        std::vector<u8> hotmark(W, 0);
        std::vector<u32> hotid(W, 0);
        std::vector<u32> starts_rat(m_fb.rat.size());
        std::vector<u32> starts_alg(m_fb.alg.size());
        std::vector<u32> hot;
        std::vector<U256> weights;
        std::vector<std::vector<u32>> buckets;
        std::vector<Relation> local;

        constexpr u32 kBlock = 1024;
        const i64 A64 = static_cast<i64>(A);
        // Если решето давно не даёт соотношений, дальше b расти бессмысленно:
        // нормы уже слишком велики. Ограничение подбирается от размера области.
        const u32 empty_gap = m_params.max_b_gap > 0 ? m_params.max_b_gap : std::max<u32>(4096, 8 * A);
        u32 empty_streak = 0;

        while (!m_done.load(std::memory_order_relaxed) && !stop_requested()) {
            const u32 b = static_cast<u32>(m_b_counter.fetch_add(1, std::memory_order_relaxed));
            if (b > m_max_b) {
                m_done.store(true, std::memory_order_relaxed);
                break;
            }
            m_last_b.store(b, std::memory_order_relaxed);

            // Нормы считаем в фиксированной ширине (128/256 бит). Для больших b
            // нормы выходят за 256 бит и всё равно негладкие — решето
            // останавливаем, драйвер увеличит факторные базы.
            const u32 b_bits = static_cast<u32>(std::bit_width(b));
            const bool fast_norm =
                m_m_u64_fits
                && (m_m_shift + static_cast<u32>(m_d) * std::max(m_a_bits, b_bits) + 2 < 254);
            if (!fast_norm) {
                m_done.store(true, std::memory_order_relaxed);
                break;
            }

            std::memset(ratv.data(), 0, W * sizeof(u16));
            std::memset(algv.data(), 0, W * sizeof(u16));

            prepare_weights(b, weights);

            // --- проход 1: байтовые логи ---
            for (u32 i = 0; i < m_fb.rat.size(); ++i) {
                const u32 p = m_fb.rat[i].p;
                const u32 root =
                    static_cast<u32>((static_cast<u64>(b % p) * m_rat_m_mod[i]) % p);
                const u32 j0 = static_cast<u32>((root + A) % p);
                starts_rat[i] = j0;
                const u16 lp = m_fb.rat[i].logp;
                for (u32 j = j0; j < W; j += p)
                    ratv[j] = static_cast<u16>(ratv[j] + lp);
            }
            for (u32 i = 0; i < m_fb.alg.size(); ++i) {
                const u32 p = m_fb.alg[i].p;
                const u32 bm = b % p;
                if (bm == 0) {
                    starts_alg[i] = W;
                    continue;
                }
                const u32 root = static_cast<u32>((static_cast<u64>(bm) * m_fb.alg[i].r) % p);
                const u32 j0 = static_cast<u32>((root + A) % p);
                starts_alg[i] = j0;
                const u16 lp = m_fb.alg[i].logp;
                for (u32 j = j0; j < W; j += p)
                    algv[j] = static_cast<u16>(algv[j] + lp);
            }

            // --- горячие позиции ---
            hot.clear();
            const int rat_thr = rat_threshold(b);
            for (u32 blk = 0; blk < W; blk += kBlock) {
                const u32 bend = std::min(W, blk + kBlock);
                const i64 a0 = static_cast<i64>(blk) - A64;
                const i64 a1 = static_cast<i64>(bend - 1) - A64;
                int alg_thr = std::min(alg_threshold(a0, b), alg_threshold(a1, b));
                alg_thr = std::min(alg_thr, alg_threshold((a0 + a1) / 2, b));
                for (u32 j = blk; j < bend; ++j) {
                    if (ratv[j] < rat_thr || algv[j] < alg_thr)
                        continue;
                    const i64 a = static_cast<i64>(j) - A64;
                    if (a == 0)
                        continue;
                    const u64 ua = static_cast<u64>(a < 0 ? -a : a);
                    if (((ua | b) & 1ULL) == 0)
                        continue;
                    if (std::gcd(ua, static_cast<u64>(b)) != 1)
                        continue;
                    hotmark[j] = 1;
                    hotid[j] = static_cast<u32>(hot.size());
                    hot.push_back(j);
                }
            }

            if (hot.empty()) {
                if (++empty_streak > empty_gap) {
                    m_done.store(true, std::memory_order_relaxed);
                    break;
                }
                continue;
            }

            m_stat_hot.fetch_add(hot.size(), std::memory_order_relaxed);

            // --- проход 2: точные делящие простые для горячих позиций ---
            buckets.assign(hot.size(), {});
            for (u32 i = 0; i < m_fb.rat.size(); ++i) {
                const u32 p = m_fb.rat[i].p;
                for (u32 j = starts_rat[i]; j < W; j += p) {
                    if (hotmark[j]) {
                        auto &bk = buckets[hotid[j]];
                        if (bk.size() < 96)
                            bk.push_back(i);
                    }
                }
            }
            for (u32 i = 0; i < m_fb.alg.size(); ++i) {
                const u32 j0 = starts_alg[i];
                if (j0 >= W)
                    continue;
                const u32 p = m_fb.alg[i].p;
                for (u32 j = j0; j < W; j += p) {
                    if (hotmark[j]) {
                        auto &bk = buckets[hotid[j]];
                        if (bk.size() < 160)
                            bk.push_back(0x80000000u | i);
                    }
                }
            }

            local.clear();
            for (size_t h = 0; h < hot.size(); ++h) {
                const i64 a = static_cast<i64>(hot[h]) - A64;
                std::vector<u32> rat_hits, alg_hits;
                rat_hits.reserve(buckets[h].size());
                alg_hits.reserve(buckets[h].size());
                for (u32 e : buckets[h]) {
                    if (e & 0x80000000u)
                        alg_hits.push_back(e & 0x7FFFFFFFu);
                    else
                        rat_hits.push_back(e);
                }
                Relation rel;
                if (make_relation(a, b, weights, rat_hits, alg_hits, rel))
                    local.push_back(std::move(rel));
            }

            for (u32 j : hot)
                hotmark[j] = 0;

            if (!local.empty()) {
                std::lock_guard<std::mutex> lock(m_mutex);
                for (auto &rel : local) {
                    const u64 key = (static_cast<u64>(static_cast<u32>(rel.ab[0].first + A64)) << 32)
                                    | rel.ab[0].second;
                    if (!m_seen.insert(key).second)
                        continue;
                    m_relations.push_back(std::move(rel));
                    m_stat_accepted.fetch_add(1, std::memory_order_relaxed);
                    if (m_relations.size() >= m_target) {
                        m_done.store(true, std::memory_order_relaxed);
                        break;
                    }
                }
                if (m_done.load(std::memory_order_relaxed))
                    break;
            }

            if (local.empty()) {
                if (++empty_streak > empty_gap) {
                    m_done.store(true, std::memory_order_relaxed);
                    break;
                }
            } else {
                empty_streak = 0;
            }

            report_status(b);
        }
    }
};

} // namespace bignum::gnfs
