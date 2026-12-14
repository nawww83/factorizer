#pragma once

// ---------------------------------------------------------------------------
// gnfs/relation.hpp — соотношение GNFS и его слияние.
//
// В отличие от прежней реализации (два слагаемых has_pair/a2,b2), строка
// хранит ПРОИЗВОЛЬНЫЙ список исходных пар (a,b): фильтрация больших простых
// склеивает несколько соотношений, и для извлечения квадратного корня нужно
// произведение всех (a - b*x).
//
// Степени простых хранятся полностью (не только чётность): по ним считается
// X = prod p^(E_p/2) mod N. Чётность же идёт в матрицу Гаусса.
// ---------------------------------------------------------------------------

#include "common.hpp"

namespace bignum::gnfs {

// Столбец большого простого на алгебраической стороне — это ПРОСТОЙ ИДЕАЛ
// (q, alpha - s), а не просто значение q: над q может лежать несколько
// идеалов, и склеивать соотношения по одному значению q нельзя (иначе
// чётности сойдутся, а идеал квадратом не будет). Ключ = q << 32 | s.
inline u64 alg_lp_key(u32 q, u32 s) { return (static_cast<u64>(q) << 32) | s; }
inline u32 alg_lp_prime(u64 key) { return static_cast<u32>(key >> 32); }
inline u32 alg_lp_root(u64 key) { return static_cast<u32>(key & 0xFFFFFFFFu); }

struct Relation
{
    // Рациональная сторона: индекс в RFB, полная степень.
    std::vector<u32> rat_idx;
    std::vector<u16> rat_pow;
    // Алгебраическая сторона: индекс в AFB.
    std::vector<u32> alg_idx;
    std::vector<u16> alg_pow;
    // Большие простые (ключ, полная степень) по каждой стороне: справа —
    // само простое, слева — ключ идеала alg_lp_key(q, s).
    std::vector<std::pair<u32, u16>> lp_rat;
    std::vector<std::pair<u64, u16>> lp_alg;
    // Все исходные пары (a,b) произведения.
    std::vector<std::pair<i64, u32>> ab;

    bool rat_neg = false;
    bool alg_neg = false;

    size_t total_ab() const { return ab.size(); }
};

inline void merge_pairs(const std::vector<u32> &ia, const std::vector<u16> &ea,
                        const std::vector<u32> &ib, const std::vector<u16> &eb,
                        std::vector<u32> &out_i, std::vector<u16> &out_e)
{
    out_i.clear();
    out_e.clear();
    size_t i = 0, j = 0;
    while (i < ia.size() && j < ib.size()) {
        if (ia[i] < ib[j]) {
            out_i.push_back(ia[i]);
            out_e.push_back(ea[i]);
            ++i;
        } else if (ib[j] < ia[i]) {
            out_i.push_back(ib[j]);
            out_e.push_back(eb[j]);
            ++j;
        } else {
            // Степени складываем и храним ПОЛНОСТЬЮ (не только чётность):
            // по ним считается X = prod p^(e/2) mod N при извлечении
            // рационального корня. Чётность извлекается по месту.
            const u32 e = static_cast<u32>(ea[i]) + eb[j];
            if (e != 0) {
                out_i.push_back(ia[i]);
                out_e.push_back(static_cast<u16>(e));
            }
            ++i;
            ++j;
        }
    }
    while (i < ia.size()) {
        out_i.push_back(ia[i]);
        out_e.push_back(ea[i]);
        ++i;
    }
    while (j < ib.size()) {
        out_i.push_back(ib[j]);
        out_e.push_back(eb[j]);
        ++j;
    }
}

// Слияние двух строк фильтрации: складываем степени, большие простые с чётной
// суммарной степенью исчезают.
inline Relation merge_relations(const Relation &A, const Relation &B)
{
    Relation R;
    merge_pairs(A.rat_idx, A.rat_pow, B.rat_idx, B.rat_pow, R.rat_idx, R.rat_pow);
    merge_pairs(A.alg_idx, A.alg_pow, B.alg_idx, B.alg_pow, R.alg_idx, R.alg_pow);

    auto merge_lp = [](const auto &a, const auto &b, auto &out) {
        out.clear();
        size_t i = 0, j = 0;
        while (i < a.size() && j < b.size()) {
            if (a[i].first < b[j].first) {
                out.push_back(a[i++]);
            } else if (b[j].first < a[i].first) {
                out.push_back(b[j++]);
            } else {
                const u32 e = static_cast<u32>(a[i].second) + b[j].second;
                if (e != 0)
                    out.push_back({a[i].first, static_cast<u16>(e)});
                ++i;
                ++j;
            }
        }
        while (i < a.size())
            out.push_back(a[i++]);
        while (j < b.size())
            out.push_back(b[j++]);
    };
    merge_lp(A.lp_rat, B.lp_rat, R.lp_rat);
    merge_lp(A.lp_alg, B.lp_alg, R.lp_alg);

    R.ab = A.ab;
    R.ab.insert(R.ab.end(), B.ab.begin(), B.ab.end());
    R.rat_neg = A.rat_neg ^ B.rat_neg;
    R.alg_neg = A.alg_neg ^ B.alg_neg;
    return R;
}

} // namespace bignum::gnfs
