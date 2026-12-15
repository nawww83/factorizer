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

// Представление соотношения «на месте»: те же поля, но указателями и длинами.
// Нужно, чтобы фильтр мог хранить миллионы исходных соотношений в общем
// плоском пуле (без vector в каждом) и всё же склеивать их по общим правилам.
struct RelationSpan
{
    const u32 *rat_idx = nullptr;
    const u16 *rat_pow = nullptr;
    u32 rat_n = 0;
    const u32 *alg_idx = nullptr;
    const u16 *alg_pow = nullptr;
    u32 alg_n = 0;
    const std::pair<u32, u16> *lp_rat = nullptr;
    u32 lp_rat_n = 0;
    const std::pair<u64, u16> *lp_alg = nullptr;
    u32 lp_alg_n = 0;
    const std::pair<i64, u32> *ab = nullptr;
    u32 ab_n = 0;
    bool rat_neg = false;
    bool alg_neg = false;
};

inline RelationSpan span_of(const Relation &r)
{
    RelationSpan s;
    s.rat_idx = r.rat_idx.data();
    s.rat_pow = r.rat_pow.data();
    s.rat_n = static_cast<u32>(r.rat_idx.size());
    s.alg_idx = r.alg_idx.data();
    s.alg_pow = r.alg_pow.data();
    s.alg_n = static_cast<u32>(r.alg_idx.size());
    s.lp_rat = r.lp_rat.data();
    s.lp_rat_n = static_cast<u32>(r.lp_rat.size());
    s.lp_alg = r.lp_alg.data();
    s.lp_alg_n = static_cast<u32>(r.lp_alg.size());
    s.ab = r.ab.data();
    s.ab_n = static_cast<u32>(r.ab.size());
    s.rat_neg = r.rat_neg;
    s.alg_neg = r.alg_neg;
    return s;
}

// Скопировать «вид» в полноценное соотношение (нужно для первого листа, когда
// дальше идёт слияние с векторами результата).
inline Relation relation_from_span(const RelationSpan &s)
{
    Relation r;
    if (s.rat_n) {
        r.rat_idx.assign(s.rat_idx, s.rat_idx + s.rat_n);
        r.rat_pow.assign(s.rat_pow, s.rat_pow + s.rat_n);
    }
    if (s.alg_n) {
        r.alg_idx.assign(s.alg_idx, s.alg_idx + s.alg_n);
        r.alg_pow.assign(s.alg_pow, s.alg_pow + s.alg_n);
    }
    if (s.lp_rat_n)
        r.lp_rat.assign(s.lp_rat, s.lp_rat + s.lp_rat_n);
    if (s.lp_alg_n)
        r.lp_alg.assign(s.lp_alg, s.lp_alg + s.lp_alg_n);
    if (s.ab_n)
        r.ab.assign(s.ab, s.ab + s.ab_n);
    r.rat_neg = s.rat_neg;
    r.alg_neg = s.alg_neg;
    return r;
}

// Слияние показателей: указатели + длины (плоское хранение).
inline void merge_pairs(const u32 *ia, const u16 *ea, size_t na,
                        const u32 *ib, const u16 *eb, size_t nb,
                        std::vector<u32> &out_i, std::vector<u16> &out_e)
{
    out_i.clear();
    out_e.clear();
    out_i.reserve(na + nb);
    out_e.reserve(na + nb);
    size_t i = 0, j = 0;
    while (i < na && j < nb) {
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
    while (i < na) {
        out_i.push_back(ia[i]);
        out_e.push_back(ea[i]);
        ++i;
    }
    while (j < nb) {
        out_i.push_back(ib[j]);
        out_e.push_back(eb[j]);
        ++j;
    }
}

inline void merge_pairs(const std::vector<u32> &ia, const std::vector<u16> &ea,
                        const std::vector<u32> &ib, const std::vector<u16> &eb,
                        std::vector<u32> &out_i, std::vector<u16> &out_e)
{
    merge_pairs(ia.data(), ea.data(), ia.size(), ib.data(), eb.data(), ib.size(),
                out_i, out_e);
}

// Слияние списков больших простых (ключ, степень): чётные степени исчезают.
template <typename P>
inline void merge_lp_pairs(const P *a, size_t na, const P *b, size_t nb,
                           std::vector<P> &out)
{
    out.clear();
    out.reserve(na + nb);
    size_t i = 0, j = 0;
    while (i < na && j < nb) {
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
    while (i < na)
        out.push_back(a[i++]);
    while (j < nb)
        out.push_back(b[j++]);
}

// Слияние: A — уже материализованное соотношение, B — «вид» из плоского пула.
inline Relation merge_relations(const Relation &A, const RelationSpan &B)
{
    Relation R;
    merge_pairs(A.rat_idx.data(), A.rat_pow.data(), A.rat_idx.size(),
                B.rat_idx, B.rat_pow, B.rat_n, R.rat_idx, R.rat_pow);
    merge_pairs(A.alg_idx.data(), A.alg_pow.data(), A.alg_idx.size(),
                B.alg_idx, B.alg_pow, B.alg_n, R.alg_idx, R.alg_pow);
    merge_lp_pairs(A.lp_rat.data(), A.lp_rat.size(), B.lp_rat, B.lp_rat_n, R.lp_rat);
    merge_lp_pairs(A.lp_alg.data(), A.lp_alg.size(), B.lp_alg, B.lp_alg_n, R.lp_alg);

    R.ab.reserve(A.ab.size() + B.ab_n);
    R.ab.insert(R.ab.end(), A.ab.begin(), A.ab.end());
    if (B.ab_n)
        R.ab.insert(R.ab.end(), B.ab, B.ab + B.ab_n);
    R.rat_neg = A.rat_neg ^ B.rat_neg;
    R.alg_neg = A.alg_neg ^ B.alg_neg;
    return R;
}

// Слияние двух строк фильтрации: складываем степени, большие простые с чётной
// суммарной степенью исчезают.
inline Relation merge_relations(const Relation &A, const Relation &B)
{
    return merge_relations(A, span_of(B));
}

} // namespace bignum::gnfs
