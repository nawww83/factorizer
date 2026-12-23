// Проверка знаковых коэффициентов PolyModel и их поддержки в решете/корне:
//   * сбалансированное разложение и сдвиг полинома дают f(m)=n;
//   * select_polynomial возвращает неунитарный/знаковый полином с skew >= 1;
//   * произведение простых из Relation точно равно |a-bm| и |F(a,b)|
//     для линейного и special-q решета.
// Сборка: g++ -std=c++20 -O2 -march=native -pthread -I. tests/test_poly_signs.cpp -o /tmp/test_poly_signs
#include "gnfs/sieve.hpp"

#include <iostream>

using namespace bignum::gnfs;
using T = bignum::UInt<256>;

static T ipow(T b, u32 e)
{
    T r(1);
    while (e--)
        r = r * b;
    return r;
}

static T signed_eval_at_m(const PolyModel<T> &model, const T &m)
{
    T pos(0), neg(0);
    T pw(1);
    for (size_t i = 0; i < model.coeffs.size(); ++i) {
        T term = model.coeffs[i] * pw;
        if (!model.neg.empty() && i < model.neg.size() && model.neg[i])
            neg = neg + term;
        else
            pos = pos + term;
        pw = pw * m;
    }
    return (pos >= neg) ? (pos - neg) : (neg - pos);
}

static bool verify_relations(const PolyModel<T> &model, const FactorBase &fb,
                             const std::vector<Relation> &rels, size_t &bad_rat,
                             size_t &bad_alg)
{
    for (const auto &r : rels) {
        for (const auto &ab : r.ab) {
            const i64 a = ab.first;
            const u32 b = ab.second;
            T ratnorm;
            const T bm = model.m * T(static_cast<u64>(b));
            const T ua = T(static_cast<u64>(a < 0 ? -a : a));
            if (a >= 0)
                ratnorm = (ua >= bm) ? (ua - bm) : (bm - ua);
            else
                ratnorm = bm + ua;
            T rp(1);
            for (size_t i = 0; i < r.rat_idx.size(); ++i)
                rp = rp * ipow(T(fb.rat[r.rat_idx[i]].p), r.rat_pow[i]);
            for (const auto &e : r.lp_rat)
                rp = rp * ipow(T(e.first), e.second);
            if (!(rp == ratnorm))
                ++bad_rat;

            bool algneg = false;
            const T algnorm =
                eval_homogeneous_signed(model.coeffs, model.neg, a, b, algneg);
            T ap(1);
            for (size_t i = 0; i < r.alg_idx.size(); ++i)
                ap = ap * ipow(T(fb.alg[r.alg_idx[i]].p), r.alg_pow[i]);
            for (const auto &e : r.lp_alg)
                ap = ap * ipow(T(alg_lp_prime(e.first)), e.second);
            if (!(ap == algnorm))
                ++bad_alg;
        }
    }
    return !rels.empty();
}

int main()
{
    int fails = 0;
    // 1. Выбор полинома на фиксированном 128-битном полупростом.
    const T n128 = T::fromString("211855794068653264047145484883560078423");
    PolyModel<T> sel = select_polynomial(n128, 4, 16, nullptr);
    bool saw_neg = false;
    for (bool b : sel.neg)
        saw_neg = saw_neg || b;
    // Stage 1 Клейнжунга (LLL) даёт f(m) = k*N, поэтому проверяем, что
    // f(m) ненулевое и кратно N, а не только f(m) == N.
    const T fm = signed_eval_at_m(sel, sel.m);
    const bool recon_ok = !fm.is_zero() && (fm % n128).is_zero();
    if (!recon_ok || !saw_neg || sel.skew < 1.0) {
        std::cout << "FAIL: select_polynomial recon=" << recon_ok << " signed=" << saw_neg
                  << " skew=" << sel.skew << "\n";
        ++fails;
    }

    // 2. Точное разложение норм соотношений со знаковыми коэффициентами.
    PolyModel<T> model;
    model.d = 4;
    model.m = T(1234567);
    model.coeffs = {T(11), T(7), T(5), T(3), T(1)};
    model.neg = {false, true, false, true, false};
    model.skew = 1.0;
    GnfsParams params = choose_params(140);
    params.sieve_A = 1u << 12;
    FactorBase fb = build_factor_base(model, params, nullptr);
    T n = T::fromString("633825300158679507911716700309");
    {
        GnfsSieve<T> sieve(n, model, params, fb);
        auto rels = sieve.run(100, 256, nullptr, 1);
        size_t bad_rat = 0, bad_alg = 0;
        if (!verify_relations(model, fb, rels, bad_rat, bad_alg) || bad_rat || bad_alg) {
            std::cout << "FAIL: linear rels=" << rels.size() << " bad_rat=" << bad_rat
                      << " bad_alg=" << bad_alg << "\n";
            ++fails;
        }
    }
    {
        GnfsSieve<T> sieve(n, model, params, fb);
        auto rels = sieve.run_special_q(50, params.bound_alg + 1, params.bound_alg + 20000,
                                        nullptr);
        size_t bad_rat = 0, bad_alg = 0;
        if (!verify_relations(model, fb, rels, bad_rat, bad_alg) || bad_rat || bad_alg) {
            std::cout << "FAIL: special-q rels=" << rels.size() << " bad_rat=" << bad_rat
                      << " bad_alg=" << bad_alg << "\n";
            ++fails;
        }
        const size_t max_rlp = static_cast<size_t>(std::max(0, sq_cfg().rlp));
        size_t bad_lp = 0;
        for (const auto &r : rels) {
            if (r.lp_rat.size() > max_rlp)
                ++bad_lp;
            for (const auto &e : r.lp_rat)
                if (e.first > params.lp_rat || e.second != 1)
                    ++bad_lp;
        }
        if (bad_lp) {
            std::cout << "FAIL: special-q lp_rat bad=" << bad_lp
                      << " rlp=" << sq_cfg().rlp << "\n";
            ++fails;
        }
    }

    std::cout << (fails == 0 ? "poly signs self-test: OK\n" : "poly signs self-test: FAILED\n");
    return fails == 0 ? 0 : 1;
}
