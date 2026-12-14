#pragma once

// ---------------------------------------------------------------------------
// gnfs/common.hpp — базовые типы GNFS: 64-битная модулярка, поиск корней
// полинома по простому модулю, параметры под разрядность, выбор base-m
// полинома и построение факторных баз.
//
// Главное отличие от прежней реализации (gnfs_legacy.hpp): факторная база
// строится по ГРАНИЦЕ простых (p <= bound), а корни полинома ищутся
// вероятностным алгоритмом Кантора—Цассенхауза, а не перебором всех r.
// Перебор r стоил O(p) на простое (десятки секунд на базу 2^20); CZ даёт
// O(d^2 log p), то есть на семь порядков дешевле.
// ---------------------------------------------------------------------------

#include "bignum.hpp"
#include "u128_utils.h"
#include "cpu_topology.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <limits>
#include <numeric>
#include <optional>
#include <random>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace bignum::gnfs {

using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u8 = uint8_t;
using u16 = uint16_t;

inline bool stop_requested()
{
    return ::u128::Globals::LoadStop();
}

// Пауза, прерываемая запросом остановки.
inline void interruptible_sleep(int ms)
{
    for (int waited = 0; waited < ms; waited += 50) {
        if (stop_requested())
            return;
        std::this_thread::sleep_for(std::chrono::milliseconds(std::min(50, ms - waited)));
    }
}

// --- 64-битная модулярная арифметика --------------------------------------

inline u64 mul_mod64(u64 a, u64 b, u64 m)
{
#if defined(__SIZEOF_INT128__)
    return static_cast<u64>(static_cast<unsigned __int128>(a) * b % m);
#else
    u64 res = 0;
    a %= m;
    while (b > 0) {
        if (b & 1) {
            res += a;
            if (res >= m)
                res -= m;
        }
        a += a;
        if (a >= m)
            a -= m;
        b >>= 1;
    }
    return res;
#endif
}

inline u64 pow_mod64(u64 b, u64 e, u64 m)
{
    u64 res = 1 % m;
    b %= m;
    while (e > 0) {
        if (e & 1)
            res = mul_mod64(res, b, m);
        b = mul_mod64(b, b, m);
        e >>= 1;
    }
    return res;
}

inline u64 inv_mod64(u64 a, u64 m)
{
    i64 t = 0, newt = 1;
    i64 r = static_cast<i64>(m), newr = static_cast<i64>(a % m);
    while (newr != 0) {
        const i64 q = r / newr;
        const i64 tmp_t = t - q * newt;
        t = newt;
        newt = tmp_t;
        const i64 tmp_r = r - q * newr;
        r = newr;
        newr = tmp_r;
    }
    if (r != 1)
        return 0;
    if (t < 0)
        t += static_cast<i64>(m);
    return static_cast<u64>(t);
}

// Детерминированный Миллер—Рабин для u64.
inline bool is_prime64(u64 n)
{
    if (n < 2)
        return false;
    for (u64 p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL,
                  23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p)
            return true;
        if (n % p == 0)
            return false;
    }
    u64 d = n - 1;
    const int r = static_cast<int>(std::countr_zero(d));
    d >>= r;
    for (u64 a : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL,
                  23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n <= a)
            break;
        u64 x = pow_mod64(a, d, n);
        if (x == 1 || x == n - 1)
            continue;
        bool witness = true;
        for (int i = 1; i < r; ++i) {
            x = mul_mod64(x, x, n);
            if (x == n - 1) {
                witness = false;
                break;
            }
        }
        if (witness)
            return false;
    }
    return true;
}

// Разложение 64-битного числа на два множителя (Брент). 0 — не удалось.
inline u64 brent_split64(u64 n)
{
    if ((n & 1) == 0)
        return 2;
    if (n % 3 == 0)
        return 3;
    static thread_local std::mt19937_64 rng(0x9e3779b97f4a7c15ULL);
    for (int attempt = 0; attempt < 8; ++attempt) {
        const u64 c = (rng() % (n - 1)) + 1;
        u64 y = (rng() % (n - 2)) + 2;
        const u64 m = 128;
        u64 g = 1, r = 1, q = 1, x = 0, ys = 0;
        while (g == 1) {
            x = y;
            for (u64 i = 0; i < r; ++i)
                y = (mul_mod64(y, y, n) + c) % n;
            u64 k = 0;
            while (k < r && g == 1) {
                ys = y;
                const u64 lim = std::min(m, r - k);
                for (u64 i = 0; i < lim; ++i) {
                    y = (mul_mod64(y, y, n) + c) % n;
                    q = mul_mod64(q, x > y ? x - y : y - x, n);
                }
                g = std::gcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = (mul_mod64(ys, ys, n) + c) % n;
                g = std::gcd(x > ys ? x - ys : ys - x, n);
            } while (g == 1);
        }
        if (g != n && g != 1)
            return g;
    }
    return 0;
}

// Разложить r (гарантированно <= 2^64) на простые. Используется только для
// остатка после пробного деления, поэтому факторов немного.
inline bool split_into_primes(u64 r, std::vector<u64> &out)
{
    if (r <= 1)
        return true;
    std::vector<u64> stack{r};
    while (!stack.empty()) {
        const u64 v = stack.back();
        stack.pop_back();
        if (v <= 1)
            continue;
        if (is_prime64(v)) {
            out.push_back(v);
            if (out.size() > 4)
                return false;
            continue;
        }
        const u64 d = brent_split64(v);
        if (d == 0 || d == v)
            return false;
        stack.push_back(d);
        stack.push_back(v / d);
    }
    return true;
}

// --- Полиномы над F_p -----------------------------------------------------

inline void poly_trim(std::vector<u32> &a)
{
    while (!a.empty() && a.back() == 0)
        a.pop_back();
}

inline std::vector<u32> poly_mod_p(std::vector<u32> a, const std::vector<u32> &f, u32 p)
{
    const size_t d = f.size() - 1;
    if (a.size() <= d) {
        poly_trim(a);
        return a;
    }
    const u64 inv_lead = inv_mod64(f[d], p);
    for (size_t i = a.size(); i-- > d;) {
        const u32 coef = a[i];
        if (coef == 0)
            continue;
        const u64 mult = static_cast<u64>(coef) * inv_lead % p;
        for (size_t j = 0; j <= d; ++j) {
            const u64 sub = mult * f[j] % p;
            a[i - d + j] = static_cast<u32>((a[i - d + j] + p - sub) % p);
        }
    }
    a.resize(d);
    poly_trim(a);
    return a;
}

inline std::vector<u32> poly_mul_mod_p(const std::vector<u32> &a,
                                       const std::vector<u32> &b,
                                       const std::vector<u32> &f,
                                       u32 p)
{
    std::vector<u32> prod(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); ++i) {
        if (a[i] == 0)
            continue;
        for (size_t j = 0; j < b.size(); ++j)
            prod[i + j] = static_cast<u32>((prod[i + j] + static_cast<u64>(a[i]) * b[j]) % p);
    }
    return poly_mod_p(std::move(prod), f, p);
}

inline std::vector<u32> poly_pow_mod_p(std::vector<u32> base, u64 e,
                                       const std::vector<u32> &f, u32 p)
{
    std::vector<u32> res(1, 1);
    base = poly_mod_p(std::move(base), f, p);
    while (e > 0) {
        if (e & 1)
            res = poly_mul_mod_p(res, base, f, p);
        base = poly_mul_mod_p(base, base, f, p);
        e >>= 1;
    }
    return res;
}

inline std::vector<u32> poly_gcd_mod_p(std::vector<u32> a, std::vector<u32> b, u32 p)
{
    poly_trim(a);
    poly_trim(b);
    while (!b.empty()) {
        std::vector<u32> r = poly_mod_p(std::move(a), b, p);
        a = std::move(b);
        b = std::move(r);
    }
    if (!a.empty()) {
        const u64 inv = inv_mod64(a.back(), p);
        for (auto &c : a)
            c = static_cast<u32>(static_cast<u64>(c) * inv % p);
    }
    return a;
}

// Деление a на b (b унитарен после нормировки) по модулю p.
inline std::vector<u32> poly_div_mod_p(std::vector<u32> a, const std::vector<u32> &b, u32 p)
{
    poly_trim(a);
    if (b.empty() || a.size() < b.size())
        return {};
    const size_t db = b.size() - 1;
    const u64 inv_lead = inv_mod64(b.back(), p);
    std::vector<u32> quot(a.size() - db, 0);
    for (size_t i = a.size(); i-- > db;) {
        const u64 mult = static_cast<u64>(a[i]) * inv_lead % p;
        quot[i - db] = static_cast<u32>(mult);
        for (size_t j = 0; j <= db; ++j)
            a[i - db + j] = static_cast<u32>(
                (a[i - db + j] + p - mult * b[j] % p) % p);
    }
    poly_trim(quot);
    return quot;
}

// Корни f(x) = 0 (mod p) для унитарного f.
inline std::vector<u32> poly_roots_mod_p(const std::vector<u32> &coeffs, u32 p)
{
    std::vector<u32> roots;
    if (coeffs.size() < 2 || p < 2)
        return roots;

    std::vector<u32> f(coeffs);
    for (auto &c : f)
        c %= p;
    poly_trim(f);
    if (f.size() < 2)
        return roots;

    if (p <= 128) {
        for (u32 r = 0; r < p; ++r) {
            u64 v = 0;
            for (size_t i = f.size(); i-- > 0;)
                v = (v * r + f[i]) % p;
            if (v == 0)
                roots.push_back(r);
        }
        return roots;
    }

    // Бесквадратная часть: f / gcd(f, f'). Кратные корни (p | disc) после
    // этого дают ровно по одному корню.
    std::vector<u32> deriv(f.size() > 1 ? f.size() - 1 : 0, 0);
    for (size_t i = 1; i < f.size(); ++i)
        deriv[i - 1] = static_cast<u32>(static_cast<u64>(i) * f[i] % p);
    poly_trim(deriv);
    std::vector<u32> g = poly_gcd_mod_p(f, deriv, p);
    std::vector<u32> sqfree = f;
    if (g.size() > 1) {
        sqfree = poly_div_mod_p(f, g, p);
        poly_trim(sqfree);
        if (sqfree.size() < 2)
            return roots;
    }

    // linear = gcd(sqfree, x^p - x): произведение всех линейных множителей.
    std::vector<u32> x(2, 0);
    x[1] = 1;
    std::vector<u32> xp = poly_pow_mod_p(x, p, sqfree, p);
    if (xp.empty())
        xp.resize(1, 0);
    if (xp.size() < 2)
        xp.resize(2, 0);
    xp[1] = static_cast<u32>((xp[1] + p - 1) % p); // x^p - x
    poly_trim(xp);
    std::vector<u32> linear = poly_gcd_mod_p(sqfree, xp, p);
    poly_trim(linear);
    if (linear.size() <= 1)
        return roots;

    // Расщепление на линейные множители (Кантор—Цассенхауз).
    static thread_local std::mt19937_64 rng(0xd1b54a32d192ed03ULL);
    std::vector<std::vector<u32>> work;
    work.push_back(std::move(linear));
    while (!work.empty()) {
        std::vector<u32> h = std::move(work.back());
        work.pop_back();
        poly_trim(h);
        if (h.size() <= 1)
            continue;
        if (h.size() == 2) {
            const u64 inv = inv_mod64(h[1], p);
            roots.push_back(static_cast<u32>((p - static_cast<u64>(h[0]) % p) * inv % p));
            continue;
        }
        bool split_done = false;
        for (int attempt = 0; attempt < 32 && !split_done; ++attempt) {
            const u32 c = static_cast<u32>(rng() % p);
            std::vector<u32> xc(2, 0);
            xc[0] = c;
            xc[1] = 1;
            std::vector<u32> hp = poly_pow_mod_p(xc, (p - 1) / 2, h, p);
            if (hp.empty())
                hp.resize(1, 0);
            hp[0] = static_cast<u32>((hp[0] + p - 1) % p); // hp - 1
            poly_trim(hp);
            if (hp.empty())
                continue;
            std::vector<u32> d = poly_gcd_mod_p(h, hp, p);
            poly_trim(d);
            if (d.size() > 1 && d.size() < h.size()) {
                std::vector<u32> q = poly_div_mod_p(h, d, p);
                work.push_back(std::move(d));
                work.push_back(std::move(q));
                split_done = true;
            }
        }
        if (!split_done) {
            for (u32 r = 0; r < p; ++r) {
                u64 v = 0;
                for (size_t i = f.size(); i-- > 0;)
                    v = (v * r + f[i]) % p;
                if (v == 0)
                    roots.push_back(r);
            }
        }
    }
    std::sort(roots.begin(), roots.end());
    roots.erase(std::unique(roots.begin(), roots.end()), roots.end());
    return roots;
}

// Приблизительное значение числа в long double (для порогов решета).
template <typename T>
inline long double to_long_double_u(const T &v)
{
    const u32 bits = v.bit_width();
    if (bits == 0)
        return 0.0L;
    if (bits <= 64)
        return static_cast<long double>(v.to_u64());
    const T top = v >> (bits - 64);
    return std::ldexp(static_cast<long double>(top.to_u64()), static_cast<int>(bits) - 64);
}

// --- Параметры GNFS -------------------------------------------------------
struct GnfsParams
{
    int d = 5;
    u32 bound_rat = 1u << 18;
    u32 bound_alg = 1u << 19;
    u32 lp_rat = 1u << 30;
    u32 lp_alg = 1u << 30;
    u32 sieve_A = 1u << 14;
    u32 qcb_count = 40;
    // Верхняя граница b в решете (решето идёт по b = 1,2,...).
    u32 max_b = 1u << 25;
    // Сколько подряд значений b без единого соотношения считается исчерпанием
    // области решета (0 — выбрать автоматически от размера области).
    u32 max_b_gap = 0;
    // Сколько «сырых» соотношений собирать до фильтрации, кратность к числу
    // столбцов. Больше — надёжнее и дороже.
    double raw_factor = 6.0;
};

inline GnfsParams choose_params(u32 bits)
{
    GnfsParams p;
    if (bits <= 120) {
        p.d = 4;
        p.bound_rat = 1u << 14;
        p.bound_alg = 1u << 15;
        p.lp_rat = 1u << 19;
        p.lp_alg = 1u << 19;
        p.sieve_A = 1u << 12;
    } else if (bits <= 150) {
        // Замеры (128-битное полупростое): лучший выход полных строк при
        // 2^17/2^18 и lp 2^26 — 94 с на весь конвейер (решето 42, фильтр 15,
        // СЛАУ 14, корень 19).
        p.d = 4;
        p.bound_rat = 1u << 17;
        p.bound_alg = 1u << 18;
        p.lp_rat = 1u << 26;
        p.lp_alg = 1u << 26;
        p.sieve_A = 1u << 14;
    } else if (bits <= 200) {
        p.d = 4;
        p.bound_rat = 1u << 18;
        p.bound_alg = 1u << 19;
        p.lp_rat = 1u << 27;
        p.lp_alg = 1u << 27;
        p.sieve_A = 1u << 14;
    } else if (bits <= 260) {
        p.d = 5;
        p.bound_rat = 1u << 18;
        p.bound_alg = 1u << 19;
        p.lp_rat = 1u << 29;
        p.lp_alg = 1u << 29;
        p.sieve_A = 1u << 13;
    } else if (bits <= 330) {
        p.d = 5;
        p.bound_rat = 1u << 19;
        p.bound_alg = 1u << 20;
        p.lp_rat = 1u << 30;
        p.lp_alg = 1u << 30;
        p.sieve_A = 1u << 14;
    } else if (bits <= 380) {
        p.d = 5;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 20;
        p.lp_rat = 1u << 30;
        p.lp_alg = 1u << 31;
        p.sieve_A = 1u << 14;
    } else {
        p.d = 6;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 21;
        p.lp_rat = 1u << 31;
        p.lp_alg = 1u << 31;
        p.sieve_A = 1u << 14;
    }
    return p;
}

// --- Выбор base-m полинома ------------------------------------------------

template <typename T>
inline T integer_root(const T &n, u32 d)
{
    if (n <= T(1) || d == 0)
        return n;
    if (d == 1)
        return n;
    // Начальное приближение по числу бит, затем Ньютон с проверкой.
    const u32 bits = n.bit_width();
    u32 rb = (bits + d - 1) / d + 1;
    T x = T(1) << rb;
    for (int it = 0; it < 200; ++it) {
        T pow = T(1);
        bool over = false;
        for (u32 i = 0; i < d - 1; ++i) {
            if (pow > ::bignum::ops::div_q(~T(0), x)) {
                over = true;
                break;
            }
            pow = pow * x;
        }
        if (over)
            break;
        // f = x^d - n; f' = d*x^(d-1)
        T xd = pow * x;
        T num = (xd >= n) ? (xd - n) : T(0);
        if (num.is_zero())
            return x;
        T denom = pow * T(d);
        if (denom.is_zero())
            break;
        T step = ::bignum::ops::div_q(num, denom);
        if (step.is_zero())
            break;
        T nx = (x >= step) ? (x - step) : T(0);
        if (nx >= x)
            break;
        x = nx;
    }
    // Коррекция вверх/вниз.
    auto pow_d = [&](const T &v) {
        T r(1);
        for (u32 i = 0; i < d; ++i)
            r = r * v;
        return r;
    };
    while (!x.is_zero() && pow_d(x) > n)
        x = x - T(1);
    while (pow_d(x + T(1)) <= n)
        x = x + T(1);
    return x;
}

template <typename T>
struct PolyModel
{
    int d = 5;
    T m;
    std::vector<T> coeffs; // coeffs[i] * x^i, унитарный: coeffs[d] == 1
};

// Значение однородного полинома F(a,b) = sum c_i a^i b^(d-i).
template <typename T>
inline T eval_homogeneous(const std::vector<T> &coeffs, int64_t a, uint32_t b, bool &neg)
{
    const int d = static_cast<int>(coeffs.size()) - 1;
    T pos(0), negv(0);
    const bool a_neg = (a < 0);
    const u64 ua = static_cast<u64>(a_neg ? -a : a);
    for (int i = 0; i <= d; ++i) {
        T ap(1);
        for (int k = 0; k < i; ++k)
            ap = ap * T(ua);
        T bp(1);
        for (int k = 0; k < d - i; ++k)
            bp = bp * T(b);
        T term = coeffs[i] * ap * bp;
        if (a_neg && (i & 1))
            negv = negv + term;
        else
            pos = pos + term;
    }
    if (pos >= negv) {
        neg = false;
        return pos - negv;
    }
    neg = true;
    return negv - pos;
}

template <typename T>
inline PolyModel<T> select_polynomial(const T &n, int d, u32 sample_scale,
                                      std::function<void(const std::string &)> status_cb)
{
    PolyModel<T> best;
    best.d = d;
    bool found = false;
    double best_score = 1e300;

    const T m_hi = integer_root(n, static_cast<u32>(d));
    // c_d = floor(n/m^d) == 1 требует m^d <= n < 2 m^d, т.е.
    // m >= (n/2)^(1/d). Берём с запасом вниз.
    T n_half = ::bignum::ops::div_q(n, T(2));
    T m_lo = integer_root(n_half, static_cast<u32>(d));
    if (m_lo >= m_hi)
        m_lo = (m_hi > T(4)) ? m_hi - T(m_hi / T(16)) : T(2);

    constexpr int kCandidates = 64;
    const T step = (m_hi > m_lo)
                       ? ::bignum::ops::div_q(m_hi - m_lo, T(kCandidates > 1 ? kCandidates - 1 : 1))
                       : T(0);

    for (int c = 0; c < kCandidates; ++c) {
        if (stop_requested())
            break;
        T m = (step.is_zero()) ? m_hi : (m_lo + step * T(static_cast<u64>(c)));
        if (m <= T(2))
            continue;

        // Цифры n по основанию m (младшие сначала).
        std::vector<T> coeffs;
        coeffs.reserve(d + 1);
        T temp = n;
        for (int i = 0; i < d; ++i) {
            T q = ::bignum::ops::div_q(temp, m);
            T r = temp - q * m;
            coeffs.push_back(r);
            temp = q;
        }
        coeffs.push_back(temp);
        if (coeffs.back() != T(1))
            continue; // неунитарный полином не подходит

        // Оценка размера норм: средний log2 |F(a,b)| в нескольких точках
        // области решета. Чем меньше — тем лучше полином.
        double score = 0.0;
        int cnt = 0;
        for (int t = 0; t < 12; ++t) {
            const int64_t a = static_cast<int64_t>((1ull << (sample_scale - 1))
                                                   + (static_cast<u64>(t) * 2654435761ull
                                                      % (1ull << sample_scale)));
            const uint32_t b = static_cast<uint32_t>(1 + (static_cast<u64>(t) * 40503ull
                                                          % (1ull << sample_scale)));
            bool neg = false;
            T v = eval_homogeneous(coeffs, (t & 1) ? -a : a, b, neg);
            score += static_cast<double>(v.bit_width());
            ++cnt;
        }
        score /= std::max(1, cnt);

        // Лёгкий штрих за меньший старший коэффициент (m ближе к m_hi).
        if (score < best_score) {
            best_score = score;
            best.d = d;
            best.m = m;
            best.coeffs = std::move(coeffs);
            found = true;
        }
    }
    if (!found)
        return best;
    if (status_cb) {
        std::string s = "GNFS: полином d=" + std::to_string(d) + ", m="
                        + best.m.toString() + " (" + std::to_string(best.m.bit_width())
                        + " бит), коэф.:";
        for (const auto &c : best.coeffs)
            s += " " + std::to_string(c.bit_width());
        status_cb(s);
    }
    return best;
}

// --- Факторные базы -------------------------------------------------------

struct RFBEntry
{
    u32 p;
    u8 logp;
};

struct AFBEntry
{
    u32 p;
    u32 r;
    u8 logp;
};

struct FactorBase
{
    std::vector<RFBEntry> rat;
    std::vector<AFBEntry> alg;
    // (q, s): квадратичный характер для q, где f(s) == 0 (mod q).
    std::vector<std::pair<u32, u32>> qcb;
};

template <typename T>
inline FactorBase build_factor_base(const PolyModel<T> &model, const GnfsParams &params,
                                    std::function<void(const std::string &)> status_cb)
{
    FactorBase fb;
    const u32 max_bound = std::max(params.bound_rat, params.bound_alg);
    // qcb ищем чуть выше факторных баз.
    const u32 sieve_limit = max_bound + std::max<u32>(4096, max_bound / 8);
    auto primes = ::u128::utils::primes(sieve_limit);
    if (primes.empty())
        return fb;

    const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());

    // Рациональная база — все простые до bound_rat.
    for (u32 p : primes) {
        if (p > params.bound_rat)
            break;
        u32 lp = (p >= 2) ? static_cast<u32>(std::log2(static_cast<double>(p))) : 0;
        fb.rat.push_back({p, static_cast<u8>(std::min<u32>(lp, 255))});
    }

    // Модули коэффициентов понадобятся при поиске корней; вычисляются в
    // рабочих потоках для каждого простого отдельно.

    std::vector<std::vector<AFBEntry>> local(nthreads);
    std::atomic<size_t> next{0};
    std::atomic<bool> stop_flag{false};
    std::atomic<size_t> found{0};

    // Индекс простых, входящих в алгебраическую базу.
    size_t alg_end = 0;
    while (alg_end < primes.size() && primes[alg_end] <= params.bound_alg)
        ++alg_end;

    std::vector<std::thread> workers;
    workers.reserve(nthreads);
    for (u32 t = 0; t < nthreads; ++t) {
        workers.emplace_back([&, t]() {
            ::bignum::cpu::pin_current_thread(t);
            std::vector<u32> cm(model.coeffs.size());
            const size_t chunk = 128;
            while (!stop_flag.load(std::memory_order_relaxed) && !stop_requested()) {
                const size_t base = next.fetch_add(chunk, std::memory_order_relaxed);
                if (base >= alg_end)
                    break;
                const size_t end = std::min(base + chunk, alg_end);
                for (size_t k = base; k < end; ++k) {
                    const u32 p = primes[k];
                    for (size_t i = 0; i < model.coeffs.size(); ++i)
                        cm[i] = static_cast<u32>(::bignum::ops::rem_u32(model.coeffs[i], p));
                    std::vector<u32> roots = poly_roots_mod_p(cm, p);
                    const u32 lp = static_cast<u32>(std::log2(static_cast<double>(p)));
                    for (u32 r : roots)
                        local[t].push_back({p, r, static_cast<u8>(std::min<u32>(lp, 255))});
                    found.fetch_add(roots.size(), std::memory_order_relaxed);
                }
            }
        });
    }
    for (auto &w : workers)
        if (w.joinable())
            w.join();
    if (stop_requested())
        return fb;

    for (auto &v : local) {
        for (auto &e : v)
            fb.alg.push_back(e);
    }
    std::sort(fb.alg.begin(), fb.alg.end(), [](const AFBEntry &x, const AFBEntry &y) {
        return (x.p != y.p) ? (x.p < y.p) : (x.r < y.r);
    });

    // Квадратичные характеры: простые q > баз, для которых у f есть корень s
    // с f'(s) != 0 mod q.
    for (size_t qi = alg_end; qi < primes.size() && fb.qcb.size() < params.qcb_count; ++qi) {
        if (stop_requested())
            break;
        const u32 q = primes[qi];
        std::vector<u32> cm2(model.coeffs.size());
        for (size_t i = 0; i < model.coeffs.size(); ++i)
            cm2[i] = static_cast<u32>(::bignum::ops::rem_u32(model.coeffs[i], q));
        auto roots = poly_roots_mod_p(cm2, q);
        if (roots.empty())
            continue;
        for (u32 s : roots) {
            // f'(s) по схеме Горнера.
            u64 dv = 0;
            for (size_t i = cm2.size(); i-- > 1;)
                dv = (dv * s + static_cast<u64>(i) * cm2[i]) % q;
            if (dv != 0) {
                fb.qcb.push_back({q, s});
                break;
            }
        }
    }

    if (status_cb) {
        status_cb("GNFS: факторные базы: RFB " + std::to_string(fb.rat.size())
                  + " простых до " + std::to_string(params.bound_rat) + ", AFB "
                  + std::to_string(fb.alg.size()) + " пар (p,r) до "
                  + std::to_string(params.bound_alg) + ", QCB "
                  + std::to_string(fb.qcb.size()));
    }
    return fb;
}

} // namespace bignum::gnfs
