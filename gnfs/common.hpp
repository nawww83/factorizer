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
inline std::vector<long double> real_roots_ld(const std::vector<T> &coeffs)
{
    std::vector<long double> out;
    const int d = static_cast<int>(coeffs.size()) - 1;
    if (d < 1)
        return out;
    std::vector<long double> c(static_cast<size_t>(d) + 1, 0.0L);
    for (int i = 0; i <= d; ++i)
        c[static_cast<size_t>(i)] = to_long_double_u(coeffs[static_cast<size_t>(i)]);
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
    } else if (bits <= 330) {
        // 240..320 бит (и до 330): увеличенные РФБ/АФБ, lp 2^28 и область
        // special-q 2^22 — этап 7 (см. README). Большие базы при d = 5 дают
        // заметно больше гладких норм на одно q; область 2^22 балансируется
        // по приведённому базису решётки.
        p.d = 5;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 21;
        p.lp_rat = 1u << 28;
        p.lp_alg = 1u << 28;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 22;
    } else if (bits <= 380) {
        p.d = 5;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 21;
        p.lp_rat = 1u << 30;
        p.lp_alg = 1u << 31;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 22;
    } else {
        p.d = 6;
        p.bound_rat = 1u << 20;
        p.bound_alg = 1u << 21;
        p.lp_rat = 1u << 31;
        p.lp_alg = 1u << 31;
        p.sieve_A = 1u << 14;
        p.maxbox = 1u << 22;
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
    std::vector<T> coeffs; // coeffs[i] * x^i, coeffs[d] = c_d (обычно 1)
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
inline double poly_alpha(const std::vector<T> &coeffs, u32 pmax = 64)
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
            cm[i] = ::bignum::ops::rem_u32(coeffs[i], p);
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
inline double sample_norm_bits(const std::vector<T> &coeffs, double skew, u32 sample_scale)
{
    const double B = std::ldexp(1.0, static_cast<int>(sample_scale));
    const double A = skew * B;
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
        bool neg = false;
        const T v = eval_homogeneous(coeffs, a, static_cast<uint32_t>(b), neg);
        sum += static_cast<double>(v.bit_width());
    }
    return sum / kSamples;
}

// Оптимальный перекос области A/B: минимизирует максимум |c_i| s^i (вклад
// каждого члена нормы при |a| ~ s*|b|). Стандартная формула
// s = (c_0/c_d)^(1/d) предполагает «типичные» c_i; для base-m полинома все
// промежуточные коэффициенты ~m, и optimum оказывается ≈1. Сетка по s
// логарифмическая, шаг 2^(1/16), диапазон [1, cap].
template <typename T>
inline double optimal_skew(const std::vector<T> &coeffs, double cap = 64.0)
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
        for (size_t i = 0; i < n; ++i) {
            const long double v = lc[i] + static_cast<long double>(i) * std::log(s);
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
inline PolyModel<T> select_polynomial(const T &n, int d, u32 sample_scale,
                                      std::function<void(const std::string &)> status_cb)
{
    PolyModel<T> best;
    best.d = d;
    bool found = false;
    double best_score = 1e300;
    const u32 dd = static_cast<u32>(std::max(1, d));

    // Неунитарные c_d дают более отрицательную alpha(f) за счёт проективных
    // корней по p | c_d и уменьшают m (коэффициенты ~ (N/c_d)^(1/d)).
    // Гладкие c_d (произведения малых простых) выгоднее: при том же размере
    // коэффициентов они добавляют проективные корни, а при увеличении c_d
    // растёт и число простых с проективным корнем. Список можно
    // переопределить через GNFS_POLY_LEADS.
    std::vector<u64> leads = {1, 2, 4, 6, 30030, 510510, 9699690};
    if (const char *e = std::getenv("GNFS_POLY_LEADS")) {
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

    for (u64 lead : leads) {
        if (stop_requested())
            break;
        // m: lead*m^d <= n < (lead+1)*m^d.
        T m_hi = integer_root(::bignum::ops::div_q(n, T(lead)), dd);
        T m_lo = integer_root(::bignum::ops::div_q(n, T(lead + 1)), dd);
        m_lo = m_lo + T(1);
        if (m_lo > m_hi)
            m_lo = m_hi;
        const T span = (m_hi > m_lo) ? (m_hi - m_lo) : T(0);
        int ncount = kPerLead;
        if (!span.is_zero() && span < T(static_cast<u64>(kPerLead - 1))) {
            // Узкое окно (большой c_d): перебираем каждое m, а не одно и то
            // же значение с шагом 0.
            ncount = static_cast<int>(span.to_u64()) + 1;
        }
        const T step =
            span.is_zero()
                ? T(0)
                : ::bignum::ops::div_q(span, T(ncount > 1 ? ncount - 1 : 1));

        for (int c = 0; c < ncount; ++c) {
            if (stop_requested())
                break;
            T m = span.is_zero() ? m_hi : (m_lo + step * T(static_cast<u64>(c)));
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
            if (coeffs.back() != T(lead))
                continue; // окно m не попало в этот старший коэффициент

            // alpha(f) от перекоса не зависит; перекос выбираем по минимуму
            // максимального члена нормы.
            const double alpha = poly_alpha(coeffs, 64);
            double best_skew = optimal_skew(coeffs);
            double forced_skew = 0.0;
            if (const char *e = std::getenv("GNFS_SKEW"))
                forced_skew = std::atof(e);
            if (forced_skew > 0.0)
                best_skew = forced_skew;
            const double best_bits = sample_norm_bits(coeffs, best_skew, sample_scale);
            const double score = best_bits + alpha / std::numbers::ln2;
            if (score < best_score) {
                best_score = score;
                best.d = d;
                best.m = m;
                best.coeffs = std::move(coeffs);
                best.alpha = alpha;
                best.skew = best_skew;
                found = true;
            }
        }
    }
    if (!found)
        return best;
    best.real_roots = real_roots_ld(best.coeffs);
    if (status_cb) {
        std::string s = "GNFS: полином d=" + std::to_string(d) + ", c_d="
                        + best.coeffs.back().toString() + ", m=" + best.m.toString()
                        + " (" + std::to_string(best.m.bit_width()) + " бит), alpha="
                        + std::to_string(static_cast<int>(best.alpha * 100) / 100.0)
                        + ", skew=" + std::to_string(static_cast<int>(best.skew * 100) / 100.0)
                        + ", коэф.:";
        for (const auto &co : best.coeffs)
            s += " " + std::to_string(co.bit_width());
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
                        cm[i] = static_cast<u32>(::bignum::ops::rem_u32(model.coeffs[i], p));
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
        for (size_t i = ncoef; i-- > 0;) {
            v = (v * x + ::bignum::ops::rem_u32(model.coeffs[i], static_cast<u32>(m))) % m;
        }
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
                  + static_cast<u64>(k) * ::bignum::ops::rem_u32(model.coeffs[k], p))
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
