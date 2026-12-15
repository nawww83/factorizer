// Модульный тест перечисления конгруэнций special-q (gnfs/sieve.hpp):
//   * 1000 случайных (p,k) при p >= W: множество точек sq_enum_cong обязано
//     совпасть с эталонным перебором sq_enum_lattice (базис по Гауссу) —
//     сравнение std::set<std::pair<i64,i64>>;
//   * случаи p >= Du (целочисленные шаги по столбцам) и p < Du (шаг по строке);
//   * вырожденные c1 == 0 (v = 0 mod p), c2 == 0 (u = 0 mod p), c1 == c2 == 0;
//   * реальная область special-q 2^21 (2048 x 1024) для набора p из ФБ.
//
// Сборка: g++ -std=c++20 -O2 -I. tests/test_sq_enum.cpp -o /tmp/test_sq_enum
#include "gnfs/sieve.hpp"

#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <utility>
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

using PtSet = std::set<std::pair<i64, i64>>;

// Эталон: все точки решётки c1*u + c2*v = 0 (mod p) в прямоугольнике, перебором
// по строкам (без решёточных базисов и шагов).
static PtSet brute(i64 p, i64 c1, i64 c2, i64 ulo, i64 uhi, i64 vlo, i64 vhi)
{
    PtSet s;
    i64 k = 0;
    if (c1 != 0) {
        // k = -c2 / c1 (mod p)
        i64 t = 0, nt = 1, r = p, nr = ((c1 % p) + p) % p;
        while (nr != 0) {
            const i64 q = r / nr;
            const i64 tt = t - q * nt;
            t = nt;
            nt = tt;
            const i64 rr = r - q * nr;
            r = nr;
            nr = rr;
        }
        if (t < 0)
            t += p;
        k = ((p - (((c2 % p) + p) % p) * t % p) % p + p) % p;
    }
    for (i64 v = vlo; v <= vhi; ++v) {
        if (c1 == 0) {
            if ((((c2 % p) + p) % p * (((v % p) + p) % p)) % p != 0)
                continue;
            for (i64 u = ulo; u <= uhi; ++u)
                s.insert({u, v});
            continue;
        }
        const i64 u0 = (((k * (((v % p) + p) % p)) % p - ulo) % p + p) % p;
        for (i64 u = ulo + u0; u <= uhi; u += p)
            s.insert({u, v});
    }
    return s;
}

// Эталон из самого решета: базис по Гауссу + sq_enum_lattice.
static PtSet via_lattice(i64 p, i64 c1, i64 c2, i64 ulo, i64 uhi, i64 vlo, i64 vhi)
{
    PtSet s;
    SqBasis b{1, 0, 0, 1};
    if (!sq_congruence_basis(static_cast<u32>(p), static_cast<u32>(c1),
                             static_cast<u32>(c2), b))
        return s;
    sq_enum_lattice(b.a1, b.b1, b.a2, b.b2, ulo, uhi, vlo, vhi,
                    [&](i64 u, i64 v) { s.insert({u, v}); });
    return s;
}

static PtSet via_steps(i64 p, i64 c1, i64 c2, i64 Du, i64 ulo, i64 uhi, i64 vlo, i64 vhi)
{
    PtSet s;
    const SqCong c = sq_make_cong(static_cast<u32>(p), static_cast<u32>(c1),
                                 static_cast<u32>(c2), Du, vhi - vlo + 1);
    sq_enum_cong(c, ulo, uhi, vlo, vhi, [&](i64 u, i64 v) { s.insert({u, v}); });
    return s;
}

// Прямая проверка сравнения c1*u + c2*v = 0 (mod m) — годится и для составных
// модулей (степеней простых из факторной базы).
static PtSet brute_direct(i64 m, i64 c1, i64 c2, i64 ulo, i64 uhi, i64 vlo, i64 vhi)
{
    PtSet s;
    for (i64 v = vlo; v <= vhi; ++v)
        for (i64 u = ulo; u <= uhi; ++u)
            if ((c1 * u + c2 * v) % m == 0)
                s.insert({u, v});
    return s;
}

static bool is_prime(i64 x)
{
    if (x < 2)
        return false;
    for (i64 d = 2; d * d <= x; ++d)
        if (x % d == 0)
            return false;
    return true;
}

int main()
{
    // --- 1. 1000 случайных (p,k), p >= W -----------------------------------
    std::mt19937_64 rng(20260615);
    const i64 W = 1024; // ширина окна по u (как Du/2 в реальной области)
    int compared = 0;
    for (int it = 0; it < 1000; ++it) {
        // p от W до 2^20 — весь диапазон факторной базы special-q
        i64 p = W + static_cast<i64>(rng() % (1u << 20));
        while (!is_prime(p))
            ++p;
        const i64 k = static_cast<i64>(rng() % static_cast<u64>(p));
        const i64 c1 = 1, c2 = (p - k) % p; // u = k*v (mod p)
        const i64 Du = 2 * W + 1;
        const i64 ulo = -W, uhi = ulo + Du - 1;
        const i64 V = 128 + static_cast<i64>(rng() % 384);
        const i64 vlo = -V, vhi = vlo + 2 * V;
        const PtSet ref = via_lattice(p, c1, c2, ulo, uhi, vlo, vhi);
        const PtSet got = via_steps(p, c1, c2, Du, ulo, uhi, vlo, vhi);
        ++compared;
        if (ref != got) {
            std::printf("FAIL: p=%lld k=%lld window=%lldx%lld: эталон %zu, шаги %zu\n",
                        static_cast<long long>(p), static_cast<long long>(k),
                        static_cast<long long>(Du), static_cast<long long>(2 * V + 1),
                        ref.size(), got.size());
            ++fails;
            if (fails > 5)
                break;
        }
    }
    std::printf("случайных (p,k) при p >= W сверено: %d\n", compared);
    check(compared >= 900, "сверено не менее 900 случайных (p,k)");

    // --- 2. Крайние режимы по p --------------------------------------------
    {
        struct Case
        {
            i64 Du, ulo;
            i64 p, c1, c2;
            i64 V;
            const char *name;
        };
        const i64 U = 64;
        const i64 vlo = -100;
        const i64 vhi = 200;
        const Case cases[] = {
            {2 * U + 1, -U, 97, 1, 55, 0, "p < Du (случай A)"},
            {2 * U + 1, -U, 129, 1, 7, 0, "p < Du, точки через строку"},
            {2 * U + 1, -U, 129, 0, 1, 0, "c1 == 0: v = 0 (mod p)"},
            {2 * U + 1, -U, 129, 1, 0, 0, "c2 == 0: u = 0 (mod p)"},

            {2 * U + 1, -U, 129, 7, 7, 0, "неприводимая конгруэнция"},
            {2 * U + 1, -U, 131, 5, 111, 0, "p чуть больше Du"},
            {2 * U + 1, -U, 65537, 12345, 54321, 0, "p >> Du"},
            {2 * U + 1, -U, 65537, 1, 65536 - 1, 0, "p >> Du, k = p - 1"},
            {2 * U + 1, -U, 65537, 1, 0, 0, "p >> Du, k = 0"},
        };
        for (const Case &cs : cases) {
            const PtSet ref = brute(cs.p, cs.c1, cs.c2, cs.ulo, cs.ulo + cs.Du - 1, vlo, vhi);
            const PtSet got =
                via_steps(cs.p, cs.c1, cs.c2, cs.Du, cs.ulo, cs.ulo + cs.Du - 1, vlo, vhi);
            if (ref != got) {
                std::printf("FAIL: %s (p=%lld): эталон %zu, шаги %zu\n", cs.name,
                            static_cast<long long>(cs.p), ref.size(), got.size());
                ++fails;
            }
        }
    }

    // c1 == c2 == 0 (p | q): решётка не определена — перечислять нечего, как и
    // в эталонном sq_congruence_basis.
    {
        const PtSet got = via_steps(129, 0, 0, 2 * 64 + 1, -64, 64, -100, 200);
        check(got.empty(), "c1 == c2 == 0: точек нет");
        check(via_lattice(129, 0, 0, -64, 64, -100, 200).empty(),
              "c1 == c2 == 0: эталон тоже пуст");
    }

    // --- 2б. Составные модули (степени простых в факторной базе) -----------
    // Здесь gcd(c1, mod) может быть > 1: сравнение сокращается по модулю, а при
    // c2 % gcd != 0 решений нет. Эталон — прямая проверка делимости.
    {
        const i64 U = 64, vlo = -150, vhi = 150;
        int cases = 0;
        for (i64 m = 2; m <= 4096; m = m * 3 / 2 + 1) {
            for (int rep = 0; rep < 6; ++rep) {
                const i64 c1 = static_cast<i64>(rng() % static_cast<u64>(m));
                const i64 c2 = static_cast<i64>(rng() % static_cast<u64>(m));
                const i64 Du = 2 * U + 1;
                const PtSet got = via_steps(m, c1, c2, Du, -U, U, vlo, vhi);
                ++cases;
                if (c1 == 0 && c2 == 0) {
                    check(got.empty(), "c1 == c2 == 0: точек нет");
                    continue;
                }
                const PtSet ref = brute_direct(m, c1, c2, -U, U, vlo, vhi);
                if (ref != got) {
                    std::printf("FAIL: составной модуль m=%lld c1=%lld c2=%lld: "
                                "эталон %zu, шаги %zu\n",
                                static_cast<long long>(m), static_cast<long long>(c1),
                                static_cast<long long>(c2), ref.size(), got.size());
                    ++fails;
                }
            }
        }
        // Степени простых из реальной ФБ: p^e <= 2^20, c1 кратен p (кратный
        // корень) — самые «неудобные» случаи.
        const i64 pps[] = {25, 27, 121, 169, 289, 361, 529, 841, 961, 1024, 2187,
                           3125, 4096, 6561, 15625, 32768 / 2, 59049, 65536,
                           78125, 131072, 177147, 195312, 390625, 524288, 531441};
        for (i64 m : pps) {
            for (int rep = 0; rep < 8; ++rep) {
                const i64 c1 = static_cast<i64>(rng() % static_cast<u64>(m));
                const i64 c2 = static_cast<i64>(rng() % static_cast<u64>(m));
                const i64 Du = 2 * U + 1;
                const PtSet ref = brute_direct(m, c1, c2, -U, U, vlo, vhi);
                const PtSet got = via_steps(m, c1, c2, Du, -U, U, vlo, vhi);
                ++cases;
                if (ref != got) {
                    std::printf("FAIL: modulus=%lld c1=%lld c2=%lld: эталон %zu, "
                                "шаги %zu\n",
                                static_cast<long long>(m), static_cast<long long>(c1),
                                static_cast<long long>(c2), ref.size(), got.size());
                    ++fails;
                }
            }
        }
        std::printf("составных модулей сверено: %d\n", cases);
    }

    // --- 2в. Случайные составные модули до 2^20 -----------------------------
    {
        const i64 U = 64, vlo = -150, vhi = 150, Du = 2 * U + 1;
        int cases = 0;
        for (int it = 0; it < 200; ++it) {
            const i64 m = 4 + static_cast<i64>(rng() % ((1u << 20) - 4));
            const i64 c1 = static_cast<i64>(rng() % static_cast<u64>(m));
            const i64 c2 = static_cast<i64>(rng() % static_cast<u64>(m));
            if (c1 == 0 && c2 == 0)
                continue;
            const PtSet ref = brute_direct(m, c1, c2, -U, U, vlo, vhi);
            const PtSet got = via_steps(m, c1, c2, Du, -U, U, vlo, vhi);
            ++cases;
            if (ref != got) {
                std::printf("FAIL: случайный m=%lld c1=%lld c2=%lld: эталон %zu, шаги %zu\n",
                            static_cast<long long>(m), static_cast<long long>(c1),
                            static_cast<long long>(c2), ref.size(), got.size());
                ++fails;
                if (fails > 5)
                    break;
            }
        }
        std::printf("случайных составных модулей сверено: %d\n", cases);
    }

    // --- 3. Реальная область 2^21: 2048 x 1024, p из факторной базы ---------
    {
        const i64 U = 1024, V = 512;
        const i64 Du = 2 * U + 1;
        const i64 ulo = -U, uhi = ulo + Du - 1;
        const i64 vlo = -V, vhi = vlo + 2 * V;
        int cases = 0;
        for (i64 p = 32768; p < (1 << 20) && cases < 40; p += 4093) {
            i64 pp = p;
            while (!is_prime(pp))
                ++pp;
            const i64 k = static_cast<i64>(rng() % static_cast<u64>(pp));
            const PtSet ref = via_lattice(pp, 1, (pp - k) % pp, ulo, uhi, vlo, vhi);
            const PtSet got = via_steps(pp, 1, (pp - k) % pp, Du, ulo, uhi, vlo, vhi);
            ++cases;
            if (ref != got) {
                std::printf("FAIL: область 2^21, p=%lld k=%lld: эталон %zu, шаги %zu\n",
                            static_cast<long long>(pp), static_cast<long long>(k),
                            ref.size(), got.size());
                ++fails;
            }
        }
        std::printf("проверено p в области 2^21: %d\n", cases);
    }

    if (fails == 0)
        std::printf("OK: перечисление special-q совпадает с эталоном\n");
    return fails == 0 ? 0 : 1;
}
