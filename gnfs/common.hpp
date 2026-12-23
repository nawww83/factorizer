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
#include <numbers>
#include <complex>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <limits>
#include <mutex>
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

namespace bl {

// Пул потоков с повторным использованием: итераций тысячи, создавать потоки
// на каждую слишком дорого.
class ThreadPool
{
public:
    explicit ThreadPool(u32 nthreads) : m_n(nthreads)
    {
        if (m_n <= 1)
            return;
        m_workers.reserve(m_n - 1);
        for (u32 t = 1; t < m_n; ++t)
            m_workers.emplace_back([this, t]() { worker(t); });
    }

    ~ThreadPool()
    {
        {
            std::lock_guard<std::mutex> lk(m_mutex);
            m_stop = true;
            ++m_gen;
        }
        m_cv.notify_all();
        for (auto &w : m_workers)
            if (w.joinable())
                w.join();
    }

    u32 size() const { return m_n; }

    // Выполняет fn(t) для t = 0 .. m_n-1 и ждёт завершения. Поток 0 — текущий.
    void run(const std::function<void(u32)> &fn)
    {
        if (m_n <= 1) {
            fn(0);
            return;
        }
        {
            std::lock_guard<std::mutex> lk(m_mutex);
            m_job = &fn;
            m_done = 0;
            ++m_gen;
        }
        m_cv.notify_all();
        fn(0);
        std::unique_lock<std::mutex> lk(m_mutex);
        m_done_cv.wait(lk, [this]() { return m_done + 1 >= m_n; });
        m_job = nullptr;
    }

private:
    void worker(u32 t)
    {
        u64 seen = 0;
        for (;;) {
            const std::function<void(u32)> *job = nullptr;
            {
                std::unique_lock<std::mutex> lk(m_mutex);
                m_cv.wait(lk, [this, &seen]() { return m_gen != seen; });
                seen = m_gen;
                if (m_stop)
                    return;
                job = m_job;
            }
            if (job)
                (*job)(t);
            {
                std::lock_guard<std::mutex> lk(m_mutex);
                ++m_done;
            }
            m_done_cv.notify_one();
        }
    }

    u32 m_n = 1;
    std::vector<std::thread> m_workers;
    std::mutex m_mutex;
    std::condition_variable m_cv;
    std::condition_variable m_done_cv;
    const std::function<void(u32)> *m_job = nullptr;
    u64 m_gen = 0;
    u32 m_done = 0;
    bool m_stop = false;
};

} // namespace bl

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

// --- Монтгомери для 64-битных модулей -------------------------------------
//
// В решете самая горячая операция — разложение кофактора (Поллард-ро) и
// проверка на простоту кофактора. Оба делают десятки тысяч умножений по
// модулю; деление 128/64 (`mul_mod64` через __int128 %) стоит ~30-40 тактов
// и не конвейеризуется. В форме Монтгомери умножение — это умножение 64x64
// плюс две операции по модулю 2^64, то есть ~5-8 тактов, в 4-5 раз дешевле.
struct Mont64
{
    u64 n = 1;
    u64 ninv = 0;   // -n^{-1} mod 2^64
    u64 r2 = 0;     // 2^128 mod n

    Mont64() = default;
    explicit Mont64(u64 mod) : n(mod)
    {
        u64 x = 1;
        for (int i = 0; i < 6; ++i)
            x *= 2 - n * x; // x -> n^{-1} mod 2^64
        ninv = ~x + 1;
        const unsigned __int128 t = static_cast<unsigned __int128>(1) << 64;
        const u64 r1 = static_cast<u64>(t % n);
        r2 = static_cast<u64>(static_cast<unsigned __int128>(r1) * r1 % n);
    }

    // REDC(T) = T * 2^{-64} mod n для T < n * 2^64.
    u64 redc(unsigned __int128 t) const
    {
        const u64 m = static_cast<u64>(t) * ninv;
        const unsigned __int128 u =
            (t + static_cast<unsigned __int128>(m) * n) >> 64;
        u64 r = static_cast<u64>(u);
        if (r >= n)
            r -= n;
        return r;
    }

    // REDC без финального вычитания модуля (r < n + n*eps). Ускоряет горячий
    // цикл Полларда-ро, но применимо только при n < 2^61: тогда результат
    // остаётся < ~4n и не переполняет u64 при прибавлении c.
    u64 redc_lazy(unsigned __int128 t) const
    {
        const u64 m = static_cast<u64>(t) * ninv;
        return static_cast<u64>((t + static_cast<unsigned __int128>(m) * n) >> 64);
    }

    u64 mul(u64 a, u64 b) const { return redc(static_cast<unsigned __int128>(a) * b); }

    // a -> a * 2^64 mod n
    u64 to_mont(u64 a) const
    {
        return redc(static_cast<unsigned __int128>((a % n)) * r2);
    }
};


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
    const Mont64 mo(n);
    // Сравнения идут в форме Монтгомери: 1 -> R, n-1 -> (n-1)R (mod n).
    const u64 one_m = mo.to_mont(1);
    const u64 nm1_m = mo.to_mont(n - 1);
    u64 d = n - 1;
    const int r = static_cast<int>(std::countr_zero(d));
    d >>= r;
    // База 2 отсеивает подавляющее большинство составных одним возведением.
    for (u64 a : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL,
                  23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n <= a)
            break;
        u64 x = one_m;
        u64 b = mo.to_mont(a);
        u64 e = d;
        while (e) {
            if (e & 1u)
                x = mo.mul(x, b);
            b = mo.mul(b, b);
            e >>= 1;
        }
        if (x == one_m || x == nm1_m)
            continue;
        bool witness = true;
        for (int i = 1; i < r; ++i) {
            x = mo.mul(x, x);
            if (x == nm1_m) {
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
// Одна база Миллера-Рабина: нужна только чтобы не гонять Полларда-ро по
// простому кофактору (ро на простом не находит делитель и сжигает бюджет).
// Сильные псевдопростые по базе 2 сюда попадут, но это лишь потеря выхода
// (такое число неверным соотношением не станет).
inline bool is_probable_prime2(u64 n)
{
    if ((n & 1) == 0)
        return n == 2;
    const Mont64 mo(n);
    const u64 one = mo.to_mont(1);
    u64 d = n - 1;
    const int r = static_cast<int>(std::countr_zero(d));
    d >>= r;
    u64 x = one;
    u64 b = mo.to_mont(2 % n);
    u64 e = d;
    while (e) {
        if (e & 1u)
            x = mo.mul(x, b);
        b = mo.mul(b, b);
        e >>= 1;
    }
    const u64 nm1 = mo.to_mont(n - 1);
    if (x == one || x == nm1)
        return true;
    for (int i = 1; i < r; ++i) {
        x = mo.mul(x, x);
        if (x == nm1)
            return true;
    }
    return false;
}

template <bool Lazy>
inline u64 brent_split64_impl(u64 n)
{
    if ((n & 1) == 0)
        return 2;
    if (n % 3 == 0)
        return 3;
    const Mont64 mo(n);
    auto mul = [&](u64 a, u64 b) -> u64 {
        if constexpr (Lazy)
            return mo.redc_lazy(static_cast<unsigned __int128>(a) * b);
        else
            return mo.mul(a, b);
    };
    auto step = [&](u64 y, u64 c) -> u64 {
        u64 v = mul(y, y);
        if constexpr (Lazy) {
            return v + c; // значения растут не выше ~4n (n < 2^61), u64 не течёт
        } else {
            v += c;
            if (v >= n)
                v -= n;
            return v;
        }
    };
    static thread_local std::mt19937_64 rng(0x9e3779b97f4a7c15ULL);
    for (int attempt = 0; attempt < 8; ++attempt) {
        const u64 c = mo.to_mont((rng() % (n - 1)) + 1);
        u64 y = mo.to_mont((rng() % (n - 2)) + 2);
        const u64 m = 128;
        u64 g = 1, r = 1, q = 1, x = 0, ys = 0;
        while (g == 1) {
            x = y;
            for (u64 i = 0; i < r; ++i)
                y = step(y, c);
            u64 k = 0;
            while (k < r && g == 1) {
                ys = y;
                const u64 lim = std::min(m, r - k);
                for (u64 i = 0; i < lim; ++i) {
                    y = step(y, c);
                    q = mul(q, x > y ? x - y : y - x);
                }
                g = std::gcd(q, n);
                k += m;
            }
            r <<= 1;
        }
        if (g == n) {
            do {
                ys = step(ys, c);
                g = std::gcd(x > ys ? x - ys : ys - x, n);
            } while (g == 1);
        }
        if (g != n && g != 1)
            return g;
    }
    return 0;
}

inline u64 brent_split64(u64 n)
{
    // Ленивая редукция без финального cmov допустима, пока n < 2^61: при
    // больших n используем обычный Montgomery с вычитанием.
    if (n < (u64{1} << 61))
        return brent_split64_impl<true>(n);
    return brent_split64_impl<false>(n);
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

// Действительные корни унитарного полинома (Дюран—Кернер в long double).
// Используются только для знаков вложений, поэтому абсолютной точности не
// требуется: важно лишь правильно определить знак a - b*alpha_i.
template <typename T>
inline std::vector<long double> real_roots_ld(const std::vector<T> &coeffs,
                                              const std::vector<bool> &neg = {})
{
    std::vector<long double> out;
    const int d = static_cast<int>(coeffs.size()) - 1;
    if (d < 1)
        return out;
    std::vector<long double> c(static_cast<size_t>(d) + 1, 0.0L);
    for (int i = 0; i <= d; ++i) {
        long double v = to_long_double_u(coeffs[static_cast<size_t>(i)]);
        if (!neg.empty() && static_cast<size_t>(i) < neg.size()
            && neg[static_cast<size_t>(i)])
            v = -v;
        c[static_cast<size_t>(i)] = v;
    }
    const long double lead = c[static_cast<size_t>(d)];
    if (!(lead > 0.0L))
        return out;
    for (int i = 0; i <= d; ++i)
        c[static_cast<size_t>(i)] /= lead;

    std::vector<std::complex<long double>> z(static_cast<size_t>(d));
    std::complex<long double> seed(0.4L, 0.9L), cur(1.0L, 0.0L);
    for (int i = 0; i < d; ++i) {
        z[static_cast<size_t>(i)] = cur;
        cur *= seed;
    }
    auto eval = [&](const std::complex<long double> &x) {
        std::complex<long double> v = c[static_cast<size_t>(d)];
        for (int i = d - 1; i >= 0; --i)
            v = v * x + c[static_cast<size_t>(i)];
        return v;
    };
    for (int it = 0; it < 400; ++it) {
        long double maxd = 0.0L;
        for (int i = 0; i < d; ++i) {
            std::complex<long double> den(1.0L, 0.0L);
            for (int j = 0; j < d; ++j)
                if (j != i)
                    den *= (z[static_cast<size_t>(i)] - z[static_cast<size_t>(j)]);
            if (std::abs(den) < 1e-30L)
                den = std::complex<long double>(1e-30L, 0.0L);
            const auto dz = eval(z[static_cast<size_t>(i)]) / den;
            z[static_cast<size_t>(i)] -= dz;
            maxd = std::max(maxd, std::abs(dz));
        }
        if (maxd < 1e-19L)
            break;
    }
    for (int i = 0; i < d; ++i) {
        const auto &v = z[static_cast<size_t>(i)];
        if (std::abs(v.imag()) <= 1e-10L * (1.0L + std::abs(v.real())))
            out.push_back(v.real());
    }
    std::sort(out.begin(), out.end());
    return out;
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
    // Предел числа ячеек (u,v) на поток в special-q (см. SqCfg::maxbox).
    u32 maxbox = 1u << 21;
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
    } else if (bits <= 135) {
        // 128-битное полупростое: 34 с на весь конвейер
        // (решето 7.8, фильтр 12.3, СЛАУ 5.0, корень 7.0).
        p.d = 4;
        p.bound_rat = 1u << 17;
        p.bound_alg = 1u << 18;
        p.lp_rat = 1u << 26;
        p.lp_alg = 1u << 26;
        p.sieve_A = 1u << 15;
    } else if (bits <= 170) {
        // 160-битное полупростое: 107 с (решето 42, фильтр 12, СЛАУ 39,
        // корень 13). Замеры выхода: при 2^18/2^19 и lp 2^25 полных строк
        // 1484/с на первых полосах; рост АФБ увеличивает и матрицу.
        p.d = 4;
        p.bound_rat = 1u << 18;
        p.bound_alg = 1u << 19;
        p.lp_rat = 1u << 25;
        p.lp_alg = 1u << 25;
        p.sieve_A = 1u << 16;
    } else if (bits <= 178) {
        // 176-битное полупростое: 876 с (решето 239, фильтр 72, СЛАУ 267,
        // корень 289). Замеры выхода в первой полосе A=2^16: 2^19/2^20 и
        // lp 2^26 дают 1135 полных строк/с при 125 тыс. столбцов; меньшие
        // базы (2^18/2^19) дают 670/с и требуют на 2-3 полосы больше, что в
        // сумме дороже, чем выигрыш на матрице.
        p.d = 4;
        p.bound_rat = 1u << 19;
        p.bound_alg = 1u << 20;
        p.lp_rat = 1u << 26;
        p.lp_alg = 1u << 26;
        p.sieve_A = 1u << 16;
    } else if (bits <= 220) {
        // 180..220 бит: область A = 2^16 и НИЗКАЯ граница больших простых.
        // Прямой замер на 200-битном полупростом (band 1 = |a|,b <= 2^16):
        //   lp 2^26 -> 22 031 полных строк из 2.07 млн сырых (1.06%)
        //   lp 2^25 -> 22 410 из 1.24 млн (1.81%)
        //   lp 2^24 -> 22 462 из 0.70 млн (3.2%)
        // Выход полных строк на площадь решета одинаков (lp не создаёт новых
        // гладких норм), а сырых при lp 2^24 втрое меньше — значит, втрое
        // меньше работы фильтра и памяти. Увеличение A до 2^17 и lp до 2^27
        // (первая попытка по плану) дало лишь 0.56% полных на той же площади:
        // большие нормы и лавина 1-2LP-мусора, который не склеивается.
        // Прежние настройки 2^26 = 10.6 ГБ и незавершённый прогон.
        p.d = 4;
        p.bound_rat = 1u << 19;
        p.bound_alg = 1u << 20;
        p.lp_rat = 1u << 24;
        p.lp_alg = 1u << 24;
        p.sieve_A = 1u << 16;
    } else if (bits <= 240) {
        // 220..240 бит: special-q с областью 2^21 — основной источник строк
        // (включается автоматически выше 210 бит, см. gnfs/driver.hpp).
        // Замер на 250 битах показал, что ALP=RLP=1 (4 больших простых в
        // соотношении) фильтр не склеивает (0.6% полных), поэтому остаток
        // после q должен быть гладким: lp 2^26, ALP=RLP=0 (см. README, этап 6).
        p.d = 5;
        p.bound_rat = 1u << 19;
        p.bound_alg = 1u << 20;
        p.lp_rat = 1u << 26;
        p.lp_alg = 1u << 26;
        p.sieve_A = 1u << 14;
    } else if (bits <= 260) {
        // 240..260 бит: параметры этапа 7 (см. README, этап 7); RLP=1 на
        // special-q включается автоматически с 240 бит (см. sq_effective_rlp).
        p.d = 5;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 21;
        p.lp_rat = 1u << 28;
        p.lp_alg = 1u << 28;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 22;
    } else if (bits <= 310) {
        // 260..310 бит (этап 10): d=5, РФБ 2^20, АФБ 2^21, RLP до 2^29,
        // ALP до 2^28, special-q 2^22.
        p.d = 5;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 21;
        p.lp_rat = 1u << 29;
        p.lp_alg = 1u << 28;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 22;
    } else if (bits <= 360) {
        // 310..360 бит (этап 10): РФБ 2^21, АФБ 2^22, lp 2^30/2^29,
        // область special-q 2^23.
        p.d = 5;
        p.bound_rat = 1u << 21;
        p.bound_alg = 1u << 22;
        p.lp_rat = 1u << 30;
        p.lp_alg = 1u << 29;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 23;
    } else {
        // >360 бит (этап 10): d=6, РФБ 2^21, АФБ 2^22, lp 2^31/2^30,
        // область special-q 2^23.
        p.d = 6;
        p.bound_rat = 1u << 21;
        p.bound_alg = 1u << 22;
        p.lp_rat = 1u << 31;
        p.lp_alg = 1u << 30;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 23;
    }
    return p;
}

// --- Выбор base-m полинома ------------------------------------------------

template <typename T>
inline T integer_root(const T &n, u32 d)
{
    if (n <= T(1) || d <= 1)
        return n;
    // Бинарный поиск наибольшего x с x^d <= n. Сравнение степени идёт через
    // деление (r <= limit / v), а не через произведение: для 128-битного n при
    // d = 4 верхняя граница 2^32 даёт x^d = 2^128 и переполняет T, из-за чего
    // прежний Ньютон возвращал 2^33 и выбор полинома падал.
    auto pow_le = [&](const T &v, const T &limit) {
        if (v.is_zero())
            return true;
        T r(1);
        for (u32 i = 0; i < d; ++i) {
            if (r > ::bignum::ops::div_q(limit, v))
                return false;
            r = r * v;
        }
        return true;
    };
    const u32 bits = n.bit_width();
    T lo(0);
    T hi = T(1) << ((bits + d - 1) / d);
    while (lo < hi) {
        T mid = lo + ::bignum::ops::div_q(hi - lo + T(1), T(2));
        if (pow_le(mid, n))
            lo = mid;
        else
            hi = mid - T(1);
    }
    return lo;
}

template <typename T>
struct PolyModel
{
    int d = 5;
    T m;
    std::vector<T> coeffs; // |c_i| в coeffs[i] * x^i, coeffs[d] = |c_d|
    // Знаки коэффициентов: neg[i] == true означает c_i < 0.
    // Для ведущего коэффициента neg[d] всегда false.
    std::vector<bool> neg;
    // Действительные корни f (по возрастанию). Нужны для знаковых характеров:
    // квадрат в Z[alpha] обязан быть положительным при каждом действительном
    // вложении.
    std::vector<long double> real_roots;
    double alpha = 0.0; // alpha(f) Альберта—Мёрфи (диагностика и выбор)
    // Перекос области решета: A = skew * B. Для base-m полиномов обычно
    // близок к единице, при сильной асимметрии коэффициентов растёт.
    double skew = 1.0;
    bool non_monic() const { return coeffs.size() > 1 && coeffs.back() != T(1); }
};

// Знаковый коэффициент по модулю p: (c_i mod p) в [0,p).
template <typename T>
inline u32 coeff_mod_u32(const std::vector<T> &coeffs, const std::vector<bool> &neg,
                         size_t i, u32 p)
{
    u32 r = ::bignum::ops::rem_u32(coeffs[i], p);
    if (!neg.empty() && i < neg.size() && neg[i] && r != 0)
        return p - r;
    return r;
}

template <typename T>
inline u32 coeff_mod_u32(const PolyModel<T> &model, size_t i, u32 p)
{
    return coeff_mod_u32(model.coeffs, model.neg, i, p);
}

template <typename T>
inline T eval_homogeneous_signed(const std::vector<T> &coeffs,
                                 const std::vector<bool> &neg, int64_t a, uint32_t b,
                                 bool &neg_out)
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
        const T term = coeffs[static_cast<size_t>(i)] * ap * bp;
        bool term_neg = (a_neg && (i & 1));
        if (!neg.empty() && static_cast<size_t>(i) < neg.size() && neg[static_cast<size_t>(i)])
            term_neg = !term_neg;
        if (term_neg)
            negv = negv + term;
        else
            pos = pos + term;
    }
    if (pos >= negv) {
        neg_out = false;
        return pos - negv;
    }
    neg_out = true;
    return negv - pos;
}

// Значение однородного полинома F(a,b) = sum c_i a^i b^(d-i) для
// неотрицательных коэффициентов (совместимость).
template <typename T>
inline T eval_homogeneous(const std::vector<T> &coeffs, int64_t a, uint32_t b, bool &neg)
{
    static const std::vector<bool> empty;
    return eval_homogeneous_signed(coeffs, empty, a, b, neg);
}

// α(f) Альберта—Мёрфи: поправка на делимость значений полинома малыми
// простыми. Если f имеет много корней по модулю p, значения чаще делятся на p,
// «хвостовая» часть нормы меньше и гладких значений больше. Формула
//   alpha(f) = sum_{p<=pmax} (1/(p-1) - n_p*p/(p^2-1)) * ln p,
// где n_p — число корней однородного F(a,b) на P^1(F_p): корни f по модулю p
// плюс проективный корень (a:b) = (1:0), если p | c_d. Именно проективные
// корни делают неунитарные полиномы выгодными: для p = 2, 3, 5 они дают
// заметный отрицательный вклад. Отрицательная alpha означает, что полином
// лучше среднего.
template <typename T>
inline double poly_alpha(const std::vector<T> &coeffs, u32 pmax = 256,
                         const std::vector<bool> &neg = {})
{
    double alpha = 0.0;
    std::vector<u32> cm(coeffs.size());
    for (u32 p = 2; p <= pmax; ++p) {
        bool is_p = true;
        for (u32 d = 2; d * d <= p; ++d)
            if (p % d == 0) {
                is_p = false;
                break;
            }
        if (!is_p)
            continue;
        for (size_t i = 0; i < coeffs.size(); ++i)
            cm[i] = coeff_mod_u32(coeffs, neg, i, p);
        u32 roots = 0;
        for (u32 x = 0; x < p; ++x) {
            u64 v = 0;
            for (size_t i = coeffs.size(); i-- > 0;)
                v = (v * x + cm[i]) % p;
            if (v == 0)
                ++roots;
        }
        // Проективный корень (1:0): F = c_d при b = 0, поэтому он есть ровно
        // при p | c_d.
        if (cm.back() == 0)
            ++roots;
        const double pd = static_cast<double>(p);
        alpha += (1.0 / (pd - 1.0) - static_cast<double>(roots) * pd / (pd * pd - 1.0))
                 * std::log(pd);
    }
    return alpha;
}

// Средний log2|F(a,b)| по области решета |a| <= A, b <= B (A = skew*B).
// Точки берутся детерминированной стратифицированной сеткой, оба знака a:
// именно средний размер нормы (а не граничный максимум) определяет долю
// гладких значений. alpha(f) добавляется к метрике отдельно.
template <typename T>
inline double sample_norm_bits(const std::vector<T> &coeffs, double skew, u32 sample_scale,
                               const std::vector<bool> &neg = {})
{
    // Сохраняем площадь области A*B = 2^(2*sample_scale), как в драйвере
    // решета: A = sqrt(skew)*scale, B = scale/sqrt(skew).
    const double area_scale = std::ldexp(1.0, static_cast<int>(sample_scale));
    const double sq_skew = std::sqrt(std::max(1e-9, skew));
    const double B = area_scale / sq_skew;
    const double A = area_scale * sq_skew;
    constexpr int kSamples = 96;
    double sum = 0.0;
    for (int t = 0; t < kSamples; ++t) {
        const double fb =
            static_cast<double>((static_cast<u64>(t) * 2654435761ull) % 997ull) / 997.0;
        const double fa =
            static_cast<double>((static_cast<u64>(t) * 40503ull) % 991ull) / 991.0;
        const int64_t b = 1 + static_cast<int64_t>(fb * (B - 1.0));
        int64_t a = static_cast<int64_t>((2.0 * fa - 1.0) * A);
        if (a == 0)
            a = 1;
        bool neg_out = false;
        const T v = eval_homogeneous_signed(coeffs, neg, a,
                                            static_cast<uint32_t>(b), neg_out);
        sum += static_cast<double>(v.bit_width());
    }
    return sum / kSamples;
}

// Оптимальный перекос области A/B = s при фиксированной площади области:
// |a| ~ sqrt(s)*scale, |b| ~ scale/sqrt(s), поэтому вклад члена нормы
// |c_i| a^i b^(d-i) пропорционален |c_i| s^(i - d/2). Минимизируем максимум
// этого выражения по логарифмической сетке s с шагом 2^(1/16).
template <typename T>
inline double optimal_skew(const std::vector<T> &coeffs, double cap = 4096.0)
{
    const size_t n = coeffs.size();
    std::vector<long double> lc(n);
    for (size_t i = 0; i < n; ++i) {
        long double v = to_long_double_u(coeffs[i]);
        if (v < 0)
            v = -v;
        lc[i] = std::log(v + 1e-300L);
    }
    double best = 1.0;
    long double best_val = 1e300L;
    const int steps = static_cast<int>(std::lround(std::log2(cap) * 16.0));
    for (int t = 0; t <= steps; ++t) {
        const long double s = std::exp2(static_cast<long double>(t) / 16.0L);
        long double mx = -1e300L;
        const long double ls = std::log(s);
        const long double half_d = static_cast<long double>(n - 1) / 2.0L;
        for (size_t i = 0; i < n; ++i) {
            const long double v =
                lc[i] + (static_cast<long double>(i) - half_d) * ls;
            if (v > mx)
                mx = v;
        }
        if (mx < best_val) {
            best_val = mx;
            best = static_cast<double>(s);
        }
    }
    return std::clamp(best, 1.0, cap);
}

template <typename T>
inline void consider_poly_candidate(const T &m, std::vector<T> &&coeffs,
                                    std::vector<bool> &&neg, int d, u32 sample_scale,
                                    double forced_skew, PolyModel<T> &best, double &best_score,
                                    bool &found)
{
    if (coeffs.size() != static_cast<size_t>(d) + 1)
        return;
    if (coeffs.back().is_zero())
        return;
    if (neg.size() != coeffs.size())
        neg.assign(coeffs.size(), false);
    neg[static_cast<size_t>(d)] = false;
    const double alpha = poly_alpha(coeffs, 256, neg);
    double skew = optimal_skew(coeffs, 4096.0);
    if (forced_skew > 0.0)
        skew = forced_skew;
    const double bits = sample_norm_bits(coeffs, skew, sample_scale, neg);
    // Учитываем и рациональную сторону |a - b*m|: при фиксированной площади
    // области типичное b ~ 2^sample_scale/sqrt(skew), поэтому её вклад в
    // логарифм нормы равен log2(m) - 0.5*log2(skew). Без этого LLL-полиномы
    // с большим m проигрывали бы только по алгебраической норме, хотя
    // рациональная сторона у них хуже.
    const double log2m = std::log2(to_long_double_u(m));
    const double rat_bits = log2m - 0.5 * std::log2(std::max(1.0, skew));
    // Рациональная сторона чувствительнее к росту нормы: при специальном
    // решете алгебраическая норма уже содержит q, а гладкость |a-bm|
    // определяет долю принятых соотношений. Вес 1.5 подобран по замерам
    // выхода на 256-битной контрольной выборке.
    const double score = bits + alpha / std::numbers::ln2 + 1.5 * rat_bits;
    if (score < best_score) {
        best_score = score;
        best.d = d;
        best.m = m;
        best.coeffs = std::move(coeffs);
        best.neg = std::move(neg);
        best.alpha = alpha;
        best.skew = skew;
        found = true;
    }
}

// Сбалансированное разложение n по основанию m:
// n = sum c_i m^i, |c_i| <= m/2, знаки хранятся в neg.
template <typename T>
inline bool balanced_base_m(const T &n, const T &m, int d, std::vector<T> &coeffs,
                            std::vector<bool> &neg)
{
    if (d < 1 || m <= T(2))
        return false;
    coeffs.assign(static_cast<size_t>(d) + 1, T(0));
    neg.assign(static_cast<size_t>(d) + 1, false);
    T temp = n;
    for (int i = 0; i < d; ++i) {
        T q = ::bignum::ops::div_q(temp, m);
        T r = temp - q * m;
        if (r + r > m) {
            coeffs[static_cast<size_t>(i)] = m - r;
            neg[static_cast<size_t>(i)] = true;
            q = q + T(1);
        } else {
            coeffs[static_cast<size_t>(i)] = r;
            neg[static_cast<size_t>(i)] = false;
        }
        temp = q;
    }
    coeffs[static_cast<size_t>(d)] = temp;
    neg[static_cast<size_t>(d)] = false;
    return true;
}

// Сдвиг полинома f(x) -> f(x + k), m -> m - k (f(m)=n сохраняется).
template <typename T>
inline bool translate_poly(const std::vector<T> &coeffs, const std::vector<bool> &neg,
                           i64 k, std::vector<T> &out_coeffs, std::vector<bool> &out_neg)
{
    const int d = static_cast<int>(coeffs.size()) - 1;
    if (d < 0)
        return false;
    static const u64 binom[8][8] = {
        {1, 0, 0, 0, 0, 0, 0, 0}, {1, 1, 0, 0, 0, 0, 0, 0},
        {1, 2, 1, 0, 0, 0, 0, 0}, {1, 3, 3, 1, 0, 0, 0, 0},
        {1, 4, 6, 4, 1, 0, 0, 0}, {1, 5, 10, 10, 5, 1, 0, 0},
        {1, 6, 15, 20, 15, 6, 1, 0}, {1, 7, 21, 35, 35, 21, 7, 1},
    };
    if (d > 7)
        return false;
    out_coeffs.assign(coeffs.size(), T(0));
    out_neg.assign(coeffs.size(), false);
    const u64 ak = static_cast<u64>(k < 0 ? -k : k);
    u64 pw[8];
    pw[0] = 1;
    for (int i = 1; i <= d; ++i)
        pw[i] = pw[i - 1] * ak;
    for (int j = 0; j <= d; ++j) {
        T pos(0), nv(0);
        for (int i = j; i <= d; ++i) {
            const u64 mult = binom[i][j] * pw[i - j];
            T term = coeffs[static_cast<size_t>(i)] * T(mult);
            bool term_neg = (!neg.empty() && static_cast<size_t>(i) < neg.size()
                             && neg[static_cast<size_t>(i)]);
            if (k < 0 && ((i - j) & 1))
                term_neg = !term_neg;
            if (term_neg)
                nv = nv + term;
            else
                pos = pos + term;
        }
        if (pos >= nv) {
            out_coeffs[static_cast<size_t>(j)] = pos - nv;
            out_neg[static_cast<size_t>(j)] = false;
        } else {
            out_coeffs[static_cast<size_t>(j)] = nv - pos;
            out_neg[static_cast<size_t>(j)] = true;
        }
    }
    out_neg[static_cast<size_t>(d)] = false;
    return true;
}

// --- LLL для Stage 1 Клейнжунга -------------------------------------------
// Ищем короткие векторы решётки многочленов f(x)=sum a_i x^i, для которых
// f(m) == 0 (mod N). Базис: (N,0,...,0) и (-m^i mod N, 0,...,S^i,...,0).
// Веса S^i задают перекос: при большом S коэффициенты при старших степенях
// получаются малыми, а при младших — большими. Для точности Грама—Шмидта
// используется 512-битная мантисса (long double для 256-битных N не хватает:
// при ортогонализации теряется ~130 бит), а целочисленные обновления векторов
// выполняются точно через UInt<2048>.
namespace kl {

template <uint32_t Bits>
struct SBig
{
    ::bignum::UInt<Bits> mag;
    bool neg = false;
    SBig() = default;
    explicit SBig(u64 v) : mag(v) {}
    static SBig from_u(const ::bignum::UInt<Bits> &v)
    {
        SBig r;
        r.mag = v;
        return r;
    }
    bool is_zero() const { return mag.is_zero(); }
    uint32_t bit_width() const { return mag.bit_width(); }
    friend SBig add_signed(const SBig &a, const SBig &b, bool sub)
    {
        if (b.is_zero())
            return a;
        const bool bneg = sub ? !b.neg : b.neg;
        if (a.is_zero()) {
            SBig r = b;
            r.neg = bneg;
            return r;
        }
        if (a.neg == bneg) {
            SBig r;
            r.mag = a.mag + b.mag;
            r.neg = a.neg;
            return r;
        }
        if (a.mag >= b.mag) {
            SBig r;
            r.mag = a.mag - b.mag;
            r.neg = a.neg;
            if (r.is_zero())
                r.neg = false;
            return r;
        }
        SBig r;
        r.mag = b.mag - a.mag;
        r.neg = bneg;
        if (r.is_zero())
            r.neg = false;
        return r;
    }
    friend SBig operator+(const SBig &a, const SBig &b) { return add_signed(a, b, false); }
    friend SBig operator-(const SBig &a, const SBig &b) { return add_signed(a, b, true); }
    friend SBig operator*(const SBig &a, const SBig &b)
    {
        SBig r;
        if (a.is_zero() || b.is_zero())
            return r;
        r.mag = a.mag * b.mag;
        r.neg = a.neg ^ b.neg;
        return r;
    }
    SBig &operator-=(const SBig &o)
    {
        *this = *this - o;
        return *this;
    }
};

struct BF
{
    static constexpr uint32_t MANT = 512;
    ::bignum::UInt<MANT> mant;
    bool neg = false;
    bool zero = true;
    int exp = 0;
    BF() = default;
    static BF from_u64(u64 v)
    {
        BF r;
        if (v == 0)
            return r;
        const uint32_t bw = 64u - static_cast<uint32_t>(__builtin_clzll(v));
        r.mant = ::bignum::UInt<MANT>(v) << (MANT - bw);
        r.exp = static_cast<int>(bw);
        r.zero = false;
        return r;
    }
    template <uint32_t Bits>
    static BF from_big(const SBig<Bits> &x)
    {
        BF r;
        if (x.is_zero())
            return r;
        r.neg = x.neg;
        r.zero = false;
        const uint32_t bw = x.mag.bit_width();
        if (bw <= MANT) {
            r.mant = ::bignum::UInt<MANT>(x.mag) << (MANT - bw);
        } else {
            auto sh = x.mag;
            sh.shr(bw - MANT);
            r.mant = sh.template truncate<MANT>();
        }
        r.exp = static_cast<int>(bw);
        return r;
    }
    static BF norm_wide(bool neg, const ::bignum::UInt<MANT * 2> &v, int exp_base)
    {
        BF r;
        if (v.is_zero())
            return r;
        r.neg = neg;
        r.zero = false;
        const uint32_t bw = v.bit_width();
        if (bw > MANT) {
            auto t = v;
            t.shr(bw - MANT);
            r.mant = t.template truncate<MANT>();
        } else {
            r.mant = ::bignum::UInt<MANT>(v) << (MANT - bw);
        }
        r.exp = exp_base + static_cast<int>(bw);
        return r;
    }
    static BF mul(const BF &a, const BF &b)
    {
        if (a.zero || b.zero)
            return BF();
        const auto w = ::bignum::UInt<MANT>::mult_ext(a.mant, b.mant);
        return norm_wide(a.neg ^ b.neg, w, a.exp + b.exp - 2 * static_cast<int>(MANT));
    }
    static BF div(const BF &a, const BF &b)
    {
        if (a.zero || b.zero)
            return BF();
        ::bignum::UInt<MANT * 2> num = ::bignum::UInt<MANT * 2>(a.mant);
        num.shl(MANT);
        ::bignum::UInt<MANT * 2> den(b.mant);
        const auto q = ::bignum::UInt<MANT * 2>::divide(num, den, nullptr);
        return norm_wide(a.neg ^ b.neg, q, a.exp - b.exp - static_cast<int>(MANT));
    }
    static int cmp_abs(const BF &a, const BF &b)
    {
        if (a.zero && b.zero)
            return 0;
        if (a.zero)
            return -1;
        if (b.zero)
            return 1;
        if (a.exp != b.exp)
            return a.exp < b.exp ? -1 : 1;
        if (a.mant == b.mant)
            return 0;
        return a.mant < b.mant ? -1 : 1;
    }
    static BF add(const BF &a, const BF &b)
    {
        if (a.zero)
            return b;
        if (b.zero)
            return a;
        if (a.neg == b.neg) {
            const BF *big = &a, *sm = &b;
            if (cmp_abs(a, b) < 0)
                std::swap(big, sm);
            const int diff = big->exp - sm->exp;
            if (diff >= static_cast<int>(MANT))
                return *big;
            auto v = ::bignum::UInt<MANT * 2>(big->mant);
            auto smm = sm->mant;
            if (diff > 0)
                smm.shr(static_cast<uint32_t>(diff));
            v.add(::bignum::UInt<MANT * 2>(smm));
            return norm_wide(big->neg, v, big->exp - static_cast<int>(MANT));
        }
        const int c = cmp_abs(a, b);
        if (c == 0)
            return BF();
        const BF *big = &a, *sm = &b;
        if (c < 0)
            std::swap(big, sm);
        const int diff = big->exp - sm->exp;
        if (diff >= static_cast<int>(MANT))
            return *big;
        auto v = ::bignum::UInt<MANT * 2>(big->mant);
        auto smm = sm->mant;
        if (diff > 0)
            smm.shr(static_cast<uint32_t>(diff));
        v.sub(::bignum::UInt<MANT * 2>(smm));
        return norm_wide(big->neg, v, big->exp - static_cast<int>(MANT));
    }
    static BF sub(const BF &a, const BF &b)
    {
        BF nb = b;
        if (!nb.zero)
            nb.neg = !nb.neg;
        return add(a, nb);
    }
    friend BF operator+(const BF &a, const BF &b) { return add(a, b); }
    friend BF operator-(const BF &a, const BF &b) { return sub(a, b); }
    friend BF operator*(const BF &a, const BF &b) { return mul(a, b); }
    friend BF operator/(const BF &a, const BF &b) { return div(a, b); }
    bool abs_greater_half() const
    {
        if (zero)
            return false;
        if (exp > 0)
            return true;
        if (exp < 0)
            return false;
        const auto half = ::bignum::UInt<MANT>(1) << (MANT - 1);
        return mant > half;
    }
    template <uint32_t Bits>
    SBig<Bits> to_round_big() const
    {
        SBig<Bits> r;
        if (zero)
            return r;
        const int e = exp;
        if (e <= 0) {
            if (e == 0) {
                r.mag = ::bignum::UInt<Bits>(1);
                r.neg = neg;
            }
            return r;
        }
        if (e >= static_cast<int>(MANT)) {
            auto v = ::bignum::UInt<Bits>(mant);
            v.shl(static_cast<uint32_t>(e - MANT));
            r.mag = v;
            r.neg = neg;
            return r;
        }
        const uint32_t sh = static_cast<uint32_t>(MANT - e);
        auto part = mant;
        part.shr(sh);
        const bool up = sh >= 1 && mant.get_bit(sh - 1);
        if (up)
            part.inc();
        r.mag = ::bignum::UInt<Bits>(part);
        r.neg = neg;
        if (r.mag.is_zero())
            r.neg = false;
        return r;
    }
};

template <uint32_t VBits = 2048>
inline std::vector<std::vector<SBig<VBits>>>
lll_reduce(std::vector<std::vector<SBig<VBits>>> B, bool &stopped)
{
    const int n = static_cast<int>(B.size());
    const int m = static_cast<int>(B[0].size());
    const BF delta = BF::from_u64(3) / BF::from_u64(4);
    std::vector<std::vector<BF>> bstar(static_cast<size_t>(n),
                                       std::vector<BF>(static_cast<size_t>(m)));
    std::vector<std::vector<BF>> mu(static_cast<size_t>(n),
                                    std::vector<BF>(static_cast<size_t>(n)));
    std::vector<BF> norm(static_cast<size_t>(n));
    auto gs = [&]() {
        for (int i = 0; i < n; ++i) {
            std::vector<BF> v(static_cast<size_t>(m));
            for (int k = 0; k < m; ++k)
                v[static_cast<size_t>(k)] = BF::from_big(B[static_cast<size_t>(i)][static_cast<size_t>(k)]);
            for (int j = 0; j < i; ++j) {
                BF num;
                for (int k = 0; k < m; ++k)
                    num = num
                          + BF::mul(BF::from_big(B[static_cast<size_t>(i)][static_cast<size_t>(k)]),
                                    bstar[static_cast<size_t>(j)][static_cast<size_t>(k)]);
                mu[static_cast<size_t>(i)][static_cast<size_t>(j)] =
                    BF::div(num, norm[static_cast<size_t>(j)]);
                for (int k = 0; k < m; ++k)
                    v[static_cast<size_t>(k)] =
                        v[static_cast<size_t>(k)]
                        - BF::mul(mu[static_cast<size_t>(i)][static_cast<size_t>(j)],
                                  bstar[static_cast<size_t>(j)][static_cast<size_t>(k)]);
            }
            bstar[static_cast<size_t>(i)] = std::move(v);
            BF nv;
            for (int k = 0; k < m; ++k)
                nv = nv
                     + BF::mul(bstar[static_cast<size_t>(i)][static_cast<size_t>(k)],
                               bstar[static_cast<size_t>(i)][static_cast<size_t>(k)]);
            norm[static_cast<size_t>(i)] = nv;
        }
    };
    gs();
    int k = 1;
    int it = 0;
    while (k < n && it < 2000) {
        if ((++it & 0x3F) == 0 && ::bignum::gnfs::stop_requested()) {
            stopped = true;
            break;
        }
        for (int j = k - 1; j >= 0; --j) {
            const BF &muj = mu[static_cast<size_t>(k)][static_cast<size_t>(j)];
            if (muj.abs_greater_half()) {
                const SBig<VBits> q = muj.to_round_big<VBits>();
                if (!q.is_zero()) {
                    for (int t = 0; t < m; ++t)
                        B[static_cast<size_t>(k)][static_cast<size_t>(t)] =
                            B[static_cast<size_t>(k)][static_cast<size_t>(t)]
                            - q * B[static_cast<size_t>(j)][static_cast<size_t>(t)];
                    gs();
                }
            }
        }
        const BF mu2 = BF::mul(mu[static_cast<size_t>(k)][static_cast<size_t>(k - 1)],
                               mu[static_cast<size_t>(k)][static_cast<size_t>(k - 1)]);
        const BF rhs = BF::mul(delta - mu2, norm[static_cast<size_t>(k - 1)]);
        if (BF::cmp_abs(norm[static_cast<size_t>(k)], rhs) >= 0) {
            ++k;
        } else {
            std::swap(B[static_cast<size_t>(k)], B[static_cast<size_t>(k - 1)]);
            gs();
            k = std::max(k - 1, 1);
        }
    }
    return B;
}

} // namespace kl

// Stage 1 Клейнжунга: перебор m и весов S, LLL в решётке f(m) == 0 (mod N).
// Получаются знаковые полиномы с c_d <= 2^32 и заметным перекосом (обычно
// skew 5..25), которые оцениваются той же метрикой, что и base-m кандидаты.
template <typename T>
inline void search_kleinjung_lattice(const T &n, int d, u32 sample_scale,
                                     const std::vector<u64> &leads, double forced_skew,
                                     PolyModel<T> &best, double &best_score, bool &found)
{
    if (d < 2 || d > 7)
        return;
    using U2048 = ::bignum::UInt<2048>;
    using SB = kl::SBig<2048>;
    const T nmax = n;
    const U2048 nbig(nmax);
    const T root = integer_root(n, static_cast<u32>(d));
    std::vector<T> ms;
    // m около корня (N/lead)^{1/d} для гладких lead: именно там base-m
    // разложение N даёт короткий вектор решётки, который LLL доводит до
    // знакового полинома с перекосом.
    for (u64 lead : leads) {
        if (lead == 0)
            continue;
        T m = integer_root(::bignum::ops::div_q(n, T(lead)), static_cast<u32>(d));
        if (m > T(2))
            ms.push_back(m);
    }
    // Плюс более грубые масштабы около N^{1/d}.
    for (int k = 1; k <= 6; ++k) {
        T m = root;
        m.shr(static_cast<uint32_t>(k));
        if (m > T(2))
            ms.push_back(m);
    }
    for (u32 div : {3u, 5u}) {
        T m = ::bignum::ops::div_q(root, T(div));
        if (m > T(2))
            ms.push_back(m);
    }
    std::sort(ms.begin(), ms.end());
    ms.erase(std::unique(ms.begin(), ms.end()), ms.end());
    if (ms.size() > 28)
        ms.resize(28);

    const u64 Svals[] = {4, 8, 12, 16, 24, 32, 48, 64};
    struct LatticeTask
    {
        T m;
        u64 S;
    };
    std::vector<LatticeTask> tasks;
    tasks.reserve(ms.size() * (sizeof(Svals) / sizeof(Svals[0])));
    for (const T &m : ms)
        for (u64 S : Svals)
            tasks.push_back({m, S});
    if (tasks.empty())
        return;

    const int cols = d + 1;
    const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());
    std::vector<PolyModel<T>> local_best(nthreads);
    std::vector<double> local_score(nthreads, 1e300);
    std::vector<bool> local_found(nthreads, false);
    std::atomic<size_t> next_task{0};

    {
        bl::ThreadPool pool(nthreads);
        pool.run([&](u32 t) {
            ::bignum::cpu::pin_current_thread(t);
            PolyModel<T> lb;
            lb.d = d;
            double ls = 1e300;
            bool lf = false;
            for (;;) {
                if (stop_requested())
                    break;
                const size_t ti = next_task.fetch_add(1, std::memory_order_relaxed);
                if (ti >= tasks.size())
                    break;
                const T &m = tasks[ti].m;
                const u64 S = tasks[ti].S;
                std::vector<std::vector<SB>> B(static_cast<size_t>(cols),
                                               std::vector<SB>(static_cast<size_t>(cols)));
                B[0][0] = SB::from_u(nbig);
                T mp(1);
                for (int i = 1; i <= d; ++i) {
                    ::bignum::ops::mult_mod(mp, m, n);
                    U2048 mod(mp);
                    U2048 neg = mod.is_zero() ? U2048(0) : (nbig - mod);
                    B[static_cast<size_t>(i)][0] = SB::from_u(neg);
                    u64 w = 1;
                    for (int j = 0; j < i; ++j)
                        w *= S;
                    B[static_cast<size_t>(i)][static_cast<size_t>(i)] = SB(u64(w));
                }
                bool stopped = false;
                auto R = kl::lll_reduce(std::move(B), stopped);
                if (stopped)
                    break;
                for (const auto &vec : R) {
                    if (vec[static_cast<size_t>(d)].is_zero())
                        continue;
                    const bool flip = vec[static_cast<size_t>(d)].neg;
                    std::vector<T> coeffs(static_cast<size_t>(cols));
                    std::vector<bool> neg(static_cast<size_t>(cols), false);
                    bool ok = true;
                    for (int j = 0; j < cols; ++j) {
                        auto v = vec[static_cast<size_t>(j)].mag;
                        bool vneg = vec[static_cast<size_t>(j)].neg;
                        if (j >= 1) {
                            u64 w = 1;
                            for (int t2 = 0; t2 < j; ++t2)
                                w *= S;
                            if (v.mod_u64(w) != 0) {
                                ok = false;
                                break;
                            }
                            v = ::bignum::ops::div_q(v, U2048(w));
                        }
                        if (v.bit_width() > T::BITS) {
                            ok = false;
                            break;
                        }
                        if (j == d && v.bit_width() > 32) {
                            ok = false;
                            break;
                        }
                        coeffs[static_cast<size_t>(j)] = T(v);
                        neg[static_cast<size_t>(j)] = vneg ^ flip;
                    }
                    if (!ok || coeffs[static_cast<size_t>(d)].is_zero()
                        || coeffs[0].is_zero())
                        continue;
                    neg[static_cast<size_t>(d)] = false;
                    // Отбрасываем полиномы с точным корнем m (например,
                    // (x-m)*x^{d-1}): у них f(m)=0, а не ненулевое кратное N,
                    // и многочлен приводим.
                    {
                        using U4096 = ::bignum::UInt<4096>;
                        const U4096 mb(m);
                        kl::SBig<4096> val;
                        for (int j = d; j >= 0; --j) {
                            val = val * kl::SBig<4096>::from_u(mb);
                            kl::SBig<4096> term;
                            term.mag = U4096(coeffs[static_cast<size_t>(j)]);
                            term.neg = neg[static_cast<size_t>(j)];
                            val = val + term;
                        }
                        if (val.is_zero())
                            continue;
                    }
                    consider_poly_candidate(m, std::move(coeffs), std::move(neg), d,
                                            sample_scale, forced_skew, lb, ls, lf);
                }
            }
            local_best[t] = std::move(lb);
            local_score[t] = ls;
            local_found[t] = lf;
        });
    }
    for (u32 t = 0; t < nthreads; ++t) {
        if (local_found[t] && (!found || local_score[t] < best_score)) {
            best = std::move(local_best[t]);
            best_score = local_score[t];
            found = true;
        }
    }
}

// Stage 1 выбора полинома по Клейнжунгу: гладкий c_d, CRT-корни
// c_d*m^d == n (mod p_1...p_k), выравнивание m по CRT и сбалансированное
// разложение n по основанию m. Полный LLL-поиск не используется, но такой
// перебор уже находит полиномы с c_{d-1}, c_{d-2} << m и skew > 1.
template <typename T>
inline void search_kleinjung_polys(const T &n, int d, u32 sample_scale,
                                   const std::vector<u64> &leads, double forced_skew,
                                   PolyModel<T> &best, double &best_score, bool &found)
{
    if (d < 2)
        return;
    const auto all_primes = ::u128::utils::primes(100);
    const int kUniform = [] {
        if (const char *e = std::getenv("GNFS_POLY_SAMPLES"))
            return std::max(0, std::atoi(e));
        return 512;
    }();

    if (!leads.empty() && !stop_requested()) {
        struct Candidate
        {
            T m;
            u64 lead;
        };
        const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());
        std::vector<std::vector<Candidate>> per_lead(leads.size());

        bl::ThreadPool pool(nthreads);
        std::atomic<size_t> next_lead{0};

        // Фаза 1: по каждому lead собираем список m-кандидатов (CRT-сдвиги и
        // равномерная выборка). Тяжёлая оценка вынесена в фазу 2, чтобы один
        // длинный lead не держал остальные потоки.
        pool.run([&](u32 t) {
            ::bignum::cpu::pin_current_thread(t);
            for (;;) {
                if (stop_requested())
                    break;
                const size_t li = next_lead.fetch_add(1, std::memory_order_relaxed);
                if (li >= leads.size())
                    break;
                const u64 lead = leads[li];
                if (lead == 0 || lead > 0xFFFFFFFFull)
                    continue;
                auto &out = per_lead[li];
                const T m_hi =
                    integer_root(::bignum::ops::div_q(n, T(lead)), static_cast<u32>(d));
                T m_lo =
                    integer_root(::bignum::ops::div_q(n, T(lead + 1)), static_cast<u32>(d));
                m_lo = m_lo + T(1);
                if (m_lo > m_hi)
                    m_lo = m_hi;
                const T span = m_hi - m_lo;
                const long double span_ld = to_long_double_u(span);
                auto add_m = [&](const T &m) {
                    if (m > T(2))
                        out.push_back({m, lead});
                };

                // Узкое окно (крупные гладкие lead): CRT не нужен, перебираем все m
                // окна [m_lo, m_hi] и m_hi+1 целиком.
                if (span_ld < 7429.0L) {
                    const T m_end = m_hi + T(1);
                    for (T m = m_lo;; ++m) {
                        if (stop_requested())
                            break;
                        add_m(m);
                        if (m >= m_end)
                            break;
                    }
                    continue;
                }
                long double target = span_ld / 32.0L;
                const long double max_m = 97.0L * 89.0L * 83.0L * 79.0L;
                if (target > max_m)
                    target = max_m;
                if (target < 7429.0L)
                    target = 7429.0L;

                // Кандидаты p в [17,100], p не делит lead и уравнение
                // lead*x^d == n (mod p) разрешимо.
                struct PR
                {
                    u32 p;
                    std::vector<u32> roots;
                };
                std::vector<PR> cand;
                for (u32 p : all_primes) {
                    if (p < 17 || p > 100)
                        continue;
                    if (lead % p == 0)
                        continue;
                    std::vector<u32> fc(static_cast<size_t>(d) + 1, 0);
                    fc[static_cast<size_t>(d)] = static_cast<u32>(lead % p);
                    fc[0] = static_cast<u32>((p - (n.mod_u64(p) % p)) % p);
                    auto rts = poly_roots_mod_p(fc, p);
                    if (!rts.empty())
                        cand.push_back({p, std::move(rts)});
                }
                std::vector<int> best_idx;
                long double best_diff = 1e300L;
                const int nc = static_cast<int>(cand.size());
                auto try_combo = [&](const std::vector<int> &idx) {
                    u64 prod = 1;
                    size_t rp = 1;
                    for (int ii : idx) {
                        prod *= cand[static_cast<size_t>(ii)].p;
                        rp *= cand[static_cast<size_t>(ii)].roots.size();
                        if (prod > 0xFFFFFFFFull || rp > 256)
                            return;
                    }
                    if (static_cast<long double>(prod) > span_ld * 2.0L)
                        return;
                    const long double dl =
                        std::fabs(std::log(static_cast<long double>(prod)) - std::log(target));
                    if (dl < best_diff) {
                        best_diff = dl;
                        best_idx = idx;
                    }
                };
                if (nc >= 3) {
                    for (int a = 0; a < nc; ++a)
                        for (int b = a + 1; b < nc; ++b)
                            for (int c = b + 1; c < nc; ++c) {
                                try_combo({a, b, c});
                                for (int e = c + 1; e < nc; ++e)
                                    try_combo({a, b, c, e});
                            }
                }
                if (best_idx.empty()) {
                    // Запасной вариант для малых разрядностей/малых окон.
                    for (int i = 0; i < nc && static_cast<int>(best_idx.size()) < 4; ++i)
                        best_idx.push_back(i);
                }
                if (best_idx.empty())
                    continue;
                std::vector<PR> chosen;
                chosen.reserve(best_idx.size());
                for (int ii : best_idx)
                    chosen.push_back(cand[static_cast<size_t>(ii)]);

                // CRT: все комбинации корней r (mod M).
                std::vector<std::pair<u64, u64>> crt = {{0, 1}};
                for (const auto &c : chosen) {
                    std::vector<std::pair<u64, u64>> next;
                    const u64 M = crt.empty() ? 1 : crt[0].second;
                    const u32 p = c.p;
                    const u64 invM = inv_mod64(M % p, p);
                    next.reserve(crt.size() * c.roots.size());
                    for (const auto &rm : crt) {
                        const u64 r = rm.first;
                        for (u32 rp : c.roots) {
                            const u64 diff = (rp + p - static_cast<u32>(r % p)) % p;
                            const u64 t = diff * invM % p;
                            next.push_back({r + M * t, M * p});
                        }
                    }
                    crt.swap(next);
                }

                for (const auto &rm : crt) {
                    if (stop_requested())
                        break;
                    const u64 r = rm.first;
                    const u64 M = rm.second;
                    if (M == 0)
                        continue;
                    // Выравниваем вниз, чтобы m0 попал в окно [m_lo, m_hi], где
                    // старший коэффициент равен lead.
                    const u64 rem = m_hi.mod_u64(M);
                    const u64 delta = (rem + M - (r % M)) % M;
                    const T m0 = (m_hi >= T(delta)) ? (m_hi - T(delta)) : m_hi;
                    for (int ts = -32; ts <= 32; ++ts) {
                        T m;
                        if (ts < 0) {
                            const T off = T(M * static_cast<u64>(-ts));
                            if (m0 <= off)
                                continue;
                            m = m0 - off;
                        } else {
                            m = m0 + T(M * static_cast<u64>(ts));
                        }
                        add_m(m);
                    }
                }

                // Дополнительное равномерное сканирование окна m: при смене m на
                // window/(samples+1) старшие цифры сбалансированного разложения
                // пробегают диапазон значений, что позволяет найти более сильный
                // перекос, чем одни только CRT-сдвиги.
                if (kUniform > 0 && span_ld >= static_cast<long double>(kUniform)
                    && !stop_requested()) {
                    const T step =
                        ::bignum::ops::div_q(span, T(static_cast<u64>(kUniform + 1)));
                    if (!step.is_zero()) {
                        for (int c = 1; c <= kUniform; ++c) {
                            if ((c & 0x3F) == 0 && stop_requested())
                                break;
                            const T m = m_lo + step * T(static_cast<u64>(c));
                            add_m(m);
                        }
                    }
                }
            }
        });

        std::vector<Candidate> candidates;
        size_t total = 0;
        for (const auto &v : per_lead)
            total += v.size();
        candidates.reserve(total);
        for (auto &v : per_lead)
            for (auto &c : v)
                candidates.push_back(std::move(c));
        std::vector<std::vector<Candidate>>().swap(per_lead);

        // Фаза 2: параллельная оценка всех кандидатов с локальным best на поток.
        if (!candidates.empty() && !stop_requested()) {
            std::vector<PolyModel<T>> local_best(nthreads);
            std::vector<double> local_score(nthreads, 1e300);
            std::vector<bool> local_found(nthreads, false);
            std::atomic<size_t> next_cand{0};
            pool.run([&](u32 t) {
                ::bignum::cpu::pin_current_thread(t);
                PolyModel<T> lb;
                lb.d = d;
                double ls = 1e300;
                bool lf = false;
                auto eval_candidate_m = [&](const T &m, u64 lead) {
                    if (m <= T(2))
                        return;
                    std::vector<T> coeffs;
                    std::vector<bool> neg;
                    if (!balanced_base_m(n, m, d, coeffs, neg))
                        return;
                    if (coeffs.back() != T(lead))
                        return;
                    const T cprev = coeffs[static_cast<size_t>(d - 1)];
                    consider_poly_candidate(m, std::vector<T>(coeffs), std::vector<bool>(neg), d,
                                            sample_scale, forced_skew, lb, ls, lf);
                    if (cprev + cprev > m) {
                        const T m1 = m + T(1);
                        std::vector<T> c2;
                        std::vector<bool> n2;
                        if (balanced_base_m(n, m1, d, c2, n2) && c2.back() == T(lead))
                            consider_poly_candidate(m1, std::move(c2), std::move(n2), d,
                                                    sample_scale, forced_skew, lb, ls, lf);
                    }
                };
                for (;;) {
                    if (stop_requested())
                        break;
                    const size_t ci = next_cand.fetch_add(1, std::memory_order_relaxed);
                    if (ci >= candidates.size())
                        break;
                    eval_candidate_m(candidates[ci].m, candidates[ci].lead);
                }
                local_best[t] = std::move(lb);
                local_score[t] = ls;
                local_found[t] = lf;
            });
            for (u32 t = 0; t < nthreads; ++t) {
                if (local_found[t] && (!found || local_score[t] < best_score)) {
                    best = std::move(local_best[t]);
                    best_score = local_score[t];
                    found = true;
                }
            }
        }
    }

    // Локальный поиск сдвига корня для лучшего найденного полинома.
    if (found && !stop_requested()) {
        const std::vector<T> orig_c = best.coeffs;
        const std::vector<bool> orig_n = best.neg;
        const T orig_m = best.m;
        for (i64 k = -16; k <= 16; ++k) {
            if (k == 0)
                continue;
            std::vector<T> tc;
            std::vector<bool> tn;
            if (!translate_poly(orig_c, orig_n, k, tc, tn))
                continue;
            T nm;
            if (k > 0) {
                if (orig_m <= T(static_cast<u64>(k)))
                    continue;
                nm = orig_m - T(static_cast<u64>(k));
            } else {
                nm = orig_m + T(static_cast<u64>(-k));
            }
            consider_poly_candidate(nm, std::move(tc), std::move(tn), d, sample_scale,
                                    forced_skew, best, best_score, found);
        }
    }
}

template <typename T>
inline PolyModel<T> select_polynomial(const T &n, int d, u32 sample_scale,
                                      std::function<void(const std::string &)> status_cb)
{
    PolyModel<T> best;
    best.d = d;
    bool found = false;
    double best_score = 1e300;
    const u32 dd = static_cast<u32>(std::max(1, d));
    double forced_skew = 0.0;
    if (const char *e = std::getenv("GNFS_SKEW"))
        forced_skew = std::atof(e);

    // Гладкие ведущие коэффициенты для Stage 1 Клейнжунга.
    std::vector<u64> leads = {60, 120, 360, 840, 2520, 5040, 15120, 30030,
                              60060, 120120, 240240, 360360, 720720, 1441440,
                              510510, 9699690};
    bool leads_overridden = false;
    if (const char *e = std::getenv("GNFS_POLY_LEADS")) {
        leads_overridden = true;
        leads.clear();
        const char *p = e;
        while (*p) {
            char *end = nullptr;
            const u64 v = std::strtoull(p, &end, 10);
            if (end == p)
                break;
            leads.push_back(v);
            p = end;
            while (*p == ':' || *p == ',')
                ++p;
        }
        if (leads.empty())
            leads.push_back(1);
    }
    const int kPerLead = [] {
        if (const char *e = std::getenv("GNFS_POLY_CAND"))
            return std::max(1, std::atoi(e));
        return 16384;
    }();

    search_kleinjung_polys(n, d, sample_scale, leads, forced_skew, best, best_score, found);
    search_kleinjung_lattice(n, d, sample_scale, leads, forced_skew, best, best_score, found);

    // Небольшой резервный перебор классических base-m полиномов (и/или
    // принудительно заданных GNFS_POLY_LEADS): некоторые малые c_d всё ещё
    // могут выигрывать по score на малых разрядностях.
    std::vector<u64> base_leads = leads_overridden ? leads : std::vector<u64>{1, 2, 4, 6};
    const int kLegacy = std::min(kPerLead, 2048);
    struct BaseTask
    {
        T m;
        u64 lead;
    };
    std::vector<BaseTask> base_tasks;
    for (u64 lead : base_leads) {
        if (stop_requested())
            break;
        if (lead == 0)
            continue;
        T m_hi = integer_root(::bignum::ops::div_q(n, T(lead)), dd);
        T m_lo = integer_root(::bignum::ops::div_q(n, T(lead + 1)), dd);
        m_lo = m_lo + T(1);
        if (m_lo > m_hi)
            m_lo = m_hi;
        const T span = (m_hi > m_lo) ? (m_hi - m_lo) : T(0);
        int ncount = kLegacy;
        if (!span.is_zero() && span < T(static_cast<u64>(kLegacy - 1)))
            ncount = static_cast<int>(span.to_u64()) + 1;
        const T step =
            span.is_zero()
                ? T(0)
                : ::bignum::ops::div_q(span, T(ncount > 1 ? ncount - 1 : 1));
        base_tasks.reserve(base_tasks.size() + static_cast<size_t>(ncount));
        for (int c = 0; c < ncount; ++c) {
            if (stop_requested())
                break;
            T m = span.is_zero() ? m_hi : (m_lo + step * T(static_cast<u64>(c)));
            if (m <= T(2))
                continue;
            base_tasks.push_back({std::move(m), lead});
        }
    }
    if (!base_tasks.empty() && !stop_requested()) {
        const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());
        std::vector<PolyModel<T>> local_best(nthreads);
        std::vector<double> local_score(nthreads, 1e300);
        std::vector<bool> local_found(nthreads, false);
        std::atomic<size_t> next_task{0};
        bl::ThreadPool pool(nthreads);
        pool.run([&](u32 t) {
            ::bignum::cpu::pin_current_thread(t);
            PolyModel<T> lb;
            lb.d = d;
            double ls = 1e300;
            bool lf = false;
            for (;;) {
                if (stop_requested())
                    break;
                const size_t ti = next_task.fetch_add(1, std::memory_order_relaxed);
                if (ti >= base_tasks.size())
                    break;
                const T &m = base_tasks[ti].m;
                const u64 lead = base_tasks[ti].lead;
                std::vector<T> coeffs;
                coeffs.reserve(static_cast<size_t>(d) + 1);
                T temp = n;
                for (int i = 0; i < d; ++i) {
                    T q = ::bignum::ops::div_q(temp, m);
                    T r = temp - q * m;
                    coeffs.push_back(r);
                    temp = q;
                }
                coeffs.push_back(temp);
                if (coeffs.back() != T(lead))
                    continue;
                std::vector<bool> neg(coeffs.size(), false);
                consider_poly_candidate(m, std::move(coeffs), std::move(neg), d, sample_scale,
                                        forced_skew, lb, ls, lf);
            }
            local_best[t] = std::move(lb);
            local_score[t] = ls;
            local_found[t] = lf;
        });
        for (u32 t = 0; t < nthreads; ++t) {
            if (local_found[t] && (!found || local_score[t] < best_score)) {
                best = std::move(local_best[t]);
                best_score = local_score[t];
                found = true;
            }
        }
    }
    if (!found)
        return best;
    if (best.neg.size() != best.coeffs.size())
        best.neg.assign(best.coeffs.size(), false);
    best.real_roots = real_roots_ld(best.coeffs, best.neg);
    if (status_cb) {
        std::string s = "GNFS: полином d=" + std::to_string(d) + ", c_d="
                        + best.coeffs.back().toString() + ", m=" + best.m.toString()
                        + " (" + std::to_string(best.m.bit_width()) + " бит), alpha="
                        + std::to_string(static_cast<int>(best.alpha * 100) / 100.0)
                        + ", skew=" + std::to_string(static_cast<int>(best.skew * 100) / 100.0)
                        + ", коэф.:";
        for (size_t i = 0; i < best.coeffs.size(); ++i) {
            const bool nneg = !best.neg.empty() && i < best.neg.size() && best.neg[i];
            s += " ";
            if (nneg)
                s += "-";
            s += std::to_string(best.coeffs[i].bit_width());
        }
        status_cb(s);
    }
    return best;
}

// --- Факторные базы -------------------------------------------------------

// Логарифм простого в фиксированной точке: значение = round(256 * log2 p).
// Масштаб 256 (1/256 бита) убирает систематическое занижение, которое было
// при хранении floor(log2 p) в u8: решето тогда переполнялось «ложно горячими»
// позициями (остаток заведомо больше lp^2) и точное деление выполнялось в
// десятки раз чаще, чем нужно. Верхняя граница: нормы у нас < 2^254, поэтому
// накопленная сумма < 256 * 254 < 65536 и помещается в u16.
inline constexpr u32 kLogScale = 256;

inline u16 fixed_log2(u32 p)
{
    // 256 * log2(p) == 256 * (биты + log2(мантисса)).
    u32 b = 0;
    u64 v = p;
    while (v > 1) {
        v >>= 1;
        ++b;
    }
    const double frac = std::log2(static_cast<double>(p) / static_cast<double>(u64(1) << b));
    return static_cast<u16>(std::lround(256.0 * (static_cast<double>(b) + frac)));
}

struct RFBEntry
{
    u32 p;
    u16 logp;
};

struct AFBEntry
{
    u32 p;
    u32 r;
    u16 logp;
};

// Сентинел «проективного» корня: для неунитарного полинома (p | c_d) все пары
// с b = 0 (mod p) делятся на p: F(a,b) = c_d*a^d (mod p). В решете такая
// запись означает условие p | b, а не a = b*r (mod p).
inline constexpr u32 kProjectiveRoot = 0xFFFFFFFFu;

// Точный квадрат? Для неунитарных полиномов нужен лишний столбец чётности:
// норма a - b*alpha равна F(a,b)/c_d, и произведение по зависимости обязано
// быть квадратом. Он квадратный, только если число строк чётно (c_d^k —
// квадрат при чётном k). Один общий столбец, включённый во все строки, и
// обеспечивает эту чётность.
inline bool is_square_u64(u64 v)
{
    if (v == 0)
        return true;
    u64 r = static_cast<u64>(std::sqrt(static_cast<double>(v)));
    for (u64 x = (r > 2 ? r - 2 : 0); x <= r + 2; ++x)
        if (x * x == v)
            return true;
    return false;
}

// Степень малого простого p^k <= bound. Решето участвует только первыми
// степенями, поэтому у гладкого числа с 2^10 * 3^6 * 5^4 в логарифм попадает
// log2(2)+log2(3)+log2(5) ~ 5 бит вместо 26, и такие числа не добирают порог
// (приходилось держать запас kSlackBits). Точные показатели всё равно считает
// пробное деление в make_relation, степени нужны только для правдоподобных логов.
struct FbPower
{
    u32 p = 0;    // простое
    u32 mod = 0;  // p^k
    u32 root = 0; // корень f по модулю p^k (для рациональной стороны 0)
    u16 logp = 0; // log2(p), как у первой степени
    u32 base = 0; // индекс первой степени в FactorBase::rat/alg
};

struct FactorBase
{
    std::vector<RFBEntry> rat;
    std::vector<AFBEntry> alg;
    // Степени малых простых (см. FbPower), отдельными списками по сторонам.
    std::vector<FbPower> pp_rat, pp_alg;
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
        fb.rat.push_back({p, fixed_log2(p)});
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
                        cm[i] = coeff_mod_u32(model, i, p);
                    std::vector<u32> roots = poly_roots_mod_p(cm, p);
                    const u16 lp = fixed_log2(p);
                    // Проективный корень при p | c_d (неунитарный полином).
                    if (cm.back() == 0)
                        roots.push_back(kProjectiveRoot);
                    for (u32 r : roots)
                        local[t].push_back({p, r, lp});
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

    // --- степени малых простых -------------------------------------------
    // Для решета: за каждую копию p в норме накапливается log2(p).
    constexpr u32 kPPBound = 1000;
    const size_t ncoef = model.coeffs.size();
    // f(x) mod m по схеме Горнера (m < 2^32).
    auto eval_mod = [&](u64 x, u64 m) {
        u64 v = 0;
        const u32 mm = static_cast<u32>(m);
        for (size_t i = ncoef; i-- > 0;)
            v = (v * x + coeff_mod_u32(model, i, mm)) % m;
        return v;
    };

    for (u32 i = 0; i < fb.rat.size() && fb.rat[i].p <= kPPBound; ++i) {
        const u32 p = fb.rat[i].p;
        u64 q = static_cast<u64>(p) * p;
        while (q <= params.bound_rat && q <= 0xFFFFFFFFull) {
            fb.pp_rat.push_back({p, static_cast<u32>(q), 0, fb.rat[i].logp, i});
            q *= p;
        }
    }

    for (u32 i = 0; i < fb.alg.size() && fb.alg[i].p <= kPPBound; ++i) {
        const u32 p = fb.alg[i].p;
        const u32 r0 = fb.alg[i].r;
        if (r0 == kProjectiveRoot)
            continue; // проективный корень: степени p не поднимаем
        // f'(r0) mod p: при 0 корень кратный, поднимать нельзя.
        u64 dv = 0;
        for (size_t k = ncoef; k-- > 1;) {
            dv = (dv * r0
                  + static_cast<u64>(k) * coeff_mod_u32(model, k, p))
                 % p;
        }
        if (dv == 0) {
            continue;
        }
        const u64 inv_dv = inv_mod64(dv, p);
        u64 q = p;
        u64 r = r0;
        while (q <= 0xFFFFFFFFull / p) {
            const u64 q2 = q * p;
            if (q2 > params.bound_alg) {
                break;
            }
            // r + t*q — корень по модулю q*p, где t = -(f(r)/q) * f'(r)^{-1}
            // (mod p). f(r) делится на q по индукции.
            const u64 fr = eval_mod(r, q2);
            const u64 t = (p - (fr / q) % p * inv_dv % p) % p;
            r += t * q;
            q = q2;
            fb.pp_alg.push_back({p, static_cast<u32>(q), static_cast<u32>(r),
                                 fb.alg[i].logp, i});
        }
    }

    // Квадратичные характеры: простые q > баз, для которых у f есть корень s
    // с f'(s) != 0 mod q.
    for (size_t qi = alg_end; qi < primes.size() && fb.qcb.size() < params.qcb_count; ++qi) {
        if (stop_requested())
            break;
        const u32 q = primes[qi];
        std::vector<u32> cm2(model.coeffs.size());
        for (size_t i = 0; i < model.coeffs.size(); ++i)
            cm2[i] = coeff_mod_u32(model, i, q);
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
