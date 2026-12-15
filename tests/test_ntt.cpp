// Модульный тест многопоточного NTT и полиномиального умножения GNFS
// (gnfs/sqrt.hpp, этап 8):
//   * conv_ntt против conv_fast на длинах K = 35 000, 100 000, 500 000
//     (полная сверка) и 4 000 000 (полная длина NTT 2^23; по умолчанию
//     проверяется плотный префикс + крайние коэффициенты, полная плотная
//     сверка с conv_fast включается аргументом `full4m`);
//   * rq_mul (NTT-ветка) против эталонной свёртки conv_fast + перенос в базу q;
//   * poly_mul_radix_q (частотная область + кэш образов f) против покоэффициентного
//     эталона на rq_mul при K > порога NTT для d = 4, 5, 6 (квадрат и произведение
//     разных полиномов, плотные и разреженные коэффициенты f).
//
// Сборка: g++ -std=c++20 -O2 -I. tests/test_ntt.cpp -o /tmp/opencode/test_ntt
// Запуск:  /tmp/opencode/test_ntt [full4m]
#include "gnfs/sqrt.hpp"

#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

using namespace bignum::gnfs;

static int fails = 0;

static void check(bool ok, const char *what)
{
    if (!ok) {
        std::printf("FAIL: %s\n", what);
        ++fails;
    }
}

static std::vector<RadixQ> poly_ref(const std::vector<RadixQ> &A,
                                    const std::vector<RadixQ> &B,
                                    const std::vector<RadixQ> &f_rq, u32 q, size_t K,
                                    size_t d)
{
    std::vector<RadixQ> prod(2 * d - 1, RadixQ(K, 0));
    for (size_t i = 0; i < d; ++i) {
        for (size_t j = 0; j < d; ++j) {
            const RadixQ term = rq_mul(A[i], B[j], q, K);
            prod[i + j] = rq_add(prod[i + j], term, q, K);
        }
    }
    for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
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

static void test_conv_fast_vs_ntt(const std::vector<size_t> &lens, bool full4m)
{
    std::mt19937_64 rng(777);
    for (size_t len : lens) {
        std::vector<u64> a(len), b(len);
        for (auto &x : a)
            x = rng() % (1u << 20);
        for (auto &x : b)
            x = rng() % (1u << 20);
        const auto t0 = std::chrono::steady_clock::now();
        const auto ntt = conv_ntt(a.data(), a.size(), b.data(), b.size());
        const double tn =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (len == 4000000 && !full4m) {
            // Полная Karatsuba-сверка 4M занимает ~2 минуты. Основную длину
            // NTT 2^23 проверяем плотным префиксом (эталон conv_fast), крайними
            // коэффициентами и нулями в середине.
            const size_t blk = 1200;
            std::fill(a.begin(), a.end(), 0);
            std::fill(b.begin(), b.end(), 0);
            for (size_t i = 0; i < blk; ++i) {
                a[i] = rng() % (1u << 20);
                b[i] = rng() % (1u << 20);
            }
            a[len - 1] = rng() % (1u << 20);
            b[len - 1] = rng() % (1u << 20);
            const auto t1 = std::chrono::steady_clock::now();
            const auto big = conv_ntt(a.data(), a.size(), b.data(), b.size());
            (void)t1;
            const auto pre = conv_fast(a.data(), blk, b.data(), blk);
            size_t bad = 0;
            if (big.size() != 2 * len - 1)
                bad++;
            for (size_t i = 0; i < pre.size() && i < big.size(); ++i)
                if (big[i] != pre[i])
                    ++bad;
            if (big[2 * len - 2] != static_cast<__int128>(a[len - 1]) * b[len - 1])
                ++bad;
            const __int128 cross0 = static_cast<__int128>(a[len - 1]) * b[0]
                                    + static_cast<__int128>(a[0]) * b[len - 1];
            if (big[len - 1] != cross0)
                ++bad;
            for (size_t i = pre.size() + 1; i < len - 1; i += (len / 17) + 1)
                if (big[i] != 0)
                    ++bad;
            std::printf("len=%zu NTT %.3fs (4M: префикс+края) %s\n", len, tn,
                        bad ? "FAIL" : "OK");
            if (bad) {
                std::printf("  mismatches=%zu\n", bad);
                ++fails;
            }
            continue;
        }
        const auto t1 = std::chrono::steady_clock::now();
        const auto fast = conv_fast(a.data(), a.size(), b.data(), b.size());
        const double tf =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
        size_t bad = 0;
        if (fast.size() != ntt.size()) {
            bad = 1;
        } else {
            for (size_t i = 0; i < fast.size(); ++i)
                if (fast[i] != ntt[i]) {
                    if (bad < 3)
                        std::printf("  mismatch at %zu: fast=%lld ntt=%lld\n", i,
                                    static_cast<long long>(fast[i]),
                                    static_cast<long long>(ntt[i]));
                    ++bad;
                }
        }
        std::printf("len=%zu conv_ntt %.3fs vs conv_fast %.3fs: %s\n", len, tn, tf,
                    bad ? "FAIL" : "OK");
        if (bad)
            ++fails;
    }
}

static void test_rq_mul_reference()
{
    u32 q = 16777213;
    const size_t K = 35000;
    std::mt19937_64 rng(4242);
    RadixQ a(K), b(K);
    for (size_t i = 0; i < K; ++i) {
        a[i] = static_cast<u32>(rng() % q);
        b[i] = static_cast<u32>(rng() % q);
    }
    std::vector<u64> av(a.begin(), a.end()), bv(b.begin(), b.end());
    const auto conv = conv_fast(av.data(), av.size(), bv.data(), bv.size());
    RadixQ ref(K, 0);
    __int128 carry = 0;
    const __int128 qq = q;
    for (size_t i = 0; i < K; ++i) {
        const __int128 cur = carry + (i < conv.size() ? conv[i] : 0);
        const __int128 rem = cur % qq;
        ref[i] = static_cast<u32>(rem);
        carry = (cur - rem) / qq;
    }
    const RadixQ got = rq_mul(a, b, q, K);
    check(got == ref, "rq_mul NTT-ветка против conv_fast + база q (K=35000)");
    std::printf("rq_mul K=%zu reference: %s\n", K, got == ref ? "OK" : "FAIL");
}

static void test_poly_mul()
{
    const u32 q = 16777213;
    const size_t K = 35000;
    const size_t d_list[] = {4, 5, 6};
    for (size_t di = 0; di < 3; ++di) {
        const size_t d = d_list[di];
        for (int mode = 0; mode < 2; ++mode) {
            for (int sq = 0; sq < 2; ++sq) {
                std::mt19937_64 rng(1234567 + d * 1000 + K + mode * 7 + sq);
                std::vector<RadixQ> A(d, RadixQ(K)), B(d, RadixQ(K)), f(d, RadixQ(K));
                for (size_t i = 0; i < d; ++i) {
                    for (size_t t = 0; t < K; ++t) {
                        A[i][t] = static_cast<u32>(rng() % q);
                        B[i][t] = static_cast<u32>(rng() % q);
                        f[i][t] = static_cast<u32>(rng() % q);
                    }
                }
                if (mode == 1) {
                    for (size_t i = 0; i < d; ++i) {
                        std::fill(f[i].begin(), f[i].end(), 0);
                        for (size_t t = 0; t < 8; ++t)
                            f[i][t] = static_cast<u32>(rng() % (1u << 20));
                    }
                }
                const auto got = poly_mul_radix_q(A, sq ? A : B, f, q, K, d);
                const auto ref = poly_ref(A, sq ? A : B, f, q, K, d);
                bool ok = got.size() == ref.size();
                if (ok)
                    for (size_t i = 0; i < got.size(); ++i)
                        if (got[i] != ref[i]) {
                            ok = false;
                            break;
                        }
                char what[160];
                std::snprintf(what, sizeof(what),
                              "poly_mul d=%zu mode=%s %s", d, mode ? "sparse-f" : "dense-f",
                              sq ? "square" : "product");
                check(ok, what);
                std::printf("%s: %s\n", what, ok ? "OK" : "FAIL");
            }
        }
    }
}

static std::vector<RadixQ> pseudo_ref(const std::vector<RadixQ> &A,
                                      const std::vector<RadixQ> &B,
                                      const std::vector<RadixQ> &f_raw, u32 cd, u32 q,
                                      size_t K, size_t d, size_t &steps)
{
    steps = 0;
    std::vector<RadixQ> prod(2 * d - 1, RadixQ(K, 0));
    for (size_t i = 0; i < d; ++i) {
        for (size_t j = 0; j < d; ++j) {
            const RadixQ term = rq_mul(A[i], B[j], q, K);
            prod[i + j] = rq_add(prod[i + j], term, q, K);
        }
    }
    for (int i = static_cast<int>(2 * d - 2); i >= static_cast<int>(d); --i) {
        const size_t ii = static_cast<size_t>(i);
        if (rq_is_zero(prod[ii]))
            continue;
        const RadixQ lead = prod[ii];
        for (size_t t = 0; t <= ii; ++t)
            prod[t] = rq_mul_scalar(prod[t], cd, q, K);
        for (size_t j = 0; j < d && j < f_raw.size(); ++j) {
            if (rq_is_zero(f_raw[j]))
                continue;
            const RadixQ sub = rq_mul(lead, f_raw[j], q, K);
            prod[ii - d + j] = rq_sub(prod[ii - d + j], sub, q, K);
        }
        prod[ii] = RadixQ(K, 0);
        ++steps;
    }
    prod.resize(d);
    return prod;
}

static void test_pseudo_mul()
{
    const u32 q = 16777213;
    const size_t d_list[] = {4, 5, 6};
    const size_t K_list[] = {300, 35000};
    for (size_t K : K_list) {
        for (size_t di = 0; di < 3; ++di) {
            const size_t d = d_list[di];
            std::mt19937_64 rng(9876543 + d * 100 + K);
            std::vector<RadixQ> A(d, RadixQ(K)), B(d, RadixQ(K));
            std::vector<RadixQ> f_raw(d, RadixQ(3, 0));
            for (size_t i = 0; i < d; ++i) {
                for (size_t t = 0; t < K; ++t) {
                    A[i][t] = static_cast<u32>(rng() % q);
                    B[i][t] = static_cast<u32>(rng() % q);
                }
                for (size_t t = 0; t < 3; ++t)
                    f_raw[i][t] = static_cast<u32>(rng() % (1u << 20));
            }
            const u32 cd = 6;
            size_t steps_got = 0, steps_ref = 0;
            const auto got =
                poly_pseudo_mul_radix_q(A, B, f_raw, cd, q, K, d, steps_got);
            const auto ref =
                pseudo_ref(A, B, f_raw, cd, q, K, d, steps_ref);
            bool ok = got.size() == ref.size() && steps_got == steps_ref;
            if (ok)
                for (size_t i = 0; i < got.size(); ++i)
                    if (got[i] != ref[i]) {
                        ok = false;
                        break;
                    }
            char what[160];
            std::snprintf(what, sizeof(what),
                          "poly_pseudo d=%zu K=%zu steps=%zu", d, K, steps_ref);
            check(ok, what);
            std::printf("%s: %s\n", what, ok ? "OK" : "FAIL");
        }
    }
}

int main(int argc, char **argv)
{
    const bool full4m = argc > 1 && std::string(argv[1]) == "full4m";
    test_conv_fast_vs_ntt({35000, 100000, 500000, 4000000}, full4m);
    test_rq_mul_reference();
    test_poly_mul();
    test_pseudo_mul();
    if (fails) {
        std::printf("FAILED: %d\n", fails);
        return 1;
    }
    std::printf("OK: NTT и полиномиальное умножение совпадают с эталоном\n");
    return 0;
}
