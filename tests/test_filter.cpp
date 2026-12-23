// Модульный тест плоского хранения листьев в FilterEngine (gnfs/filter.hpp):
//   * склейка по общим большим простым (rat и alg);
//   * зануление и уплотнение (prune + compact) мёртвых листьев;
//   * добавление новых строк после уплотнения (перенумерация листьев);
//   * повторная материализация полных строк.
// Сборка: g++ -std=c++20 -O2 -I. tests/test_filter.cpp -o /tmp/test_filter
#include "gnfs/filter.hpp"

#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>

using namespace bignum::gnfs;

static Relation mk(i64 a, std::vector<std::pair<u32, u16>> lpr = {},
                   std::vector<std::pair<u64, u16>> lpa = {}, bool rat_neg = false)
{
    Relation r;
    r.rat_idx.push_back(0);
    r.rat_pow.push_back(1);
    r.alg_idx.push_back(1);
    r.alg_pow.push_back(1);
    std::sort(lpr.begin(), lpr.end());
    std::sort(lpa.begin(), lpa.end());
    r.lp_rat = std::move(lpr);
    r.lp_alg = std::move(lpa);
    r.ab.push_back({a, 1});
    r.rat_neg = rat_neg;
    return r;
}

static int fails = 0;
static void check(bool ok, const char *what)
{
    if (!ok) {
        std::printf("FAIL: %s\n", what);
        ++fails;
    }
}

// Свернуть полные строки в «сигнатуры»: отсортированный список (a,b).
static std::multiset<std::vector<i64>> signatures(const std::vector<Relation> &rows)
{
    std::multiset<std::vector<i64>> s;
    for (const auto &r : rows) {
        std::vector<i64> v;
        for (const auto &ab : r.ab)
            v.push_back(ab.first);
        std::sort(v.begin(), v.end());
        s.insert(v);
    }
    return s;
}

static std::vector<i64> sig_of(std::initializer_list<i64> v)
{
    std::vector<i64> o(v);
    std::sort(o.begin(), o.end());
    return o;
}

int main()
{
    // Форсируем prune и compact на каждом reduce, чтобы проверить их в тесте.
    setenv("GNFS_PRUNE_AT", "1", 1);
    setenv("GNFS_COMPACT_AT", "1", 1);

    FilterEngine eng;
    std::vector<Relation> batch;
    batch.push_back(mk(1));                                          // сразу полная
    batch.push_back(mk(2, {{100, 1}}));                              // пара по 100
    batch.push_back(mk(3, {{100, 1}}));
    batch.push_back(mk(4, {}, {{alg_lp_key(7, 3), 1}}));              // пара по (7,3)
    batch.push_back(mk(5, {}, {{alg_lp_key(7, 3), 1}}));
    batch.push_back(mk(6, {{200, 1}}));                              // синглетон -> мёртв
    eng.add_all(batch);
    eng.reduce();

    auto f1 = eng.full();
    auto s1 = signatures(f1);
    auto want1 = std::multiset<std::vector<i64>>{sig_of({1}), sig_of({2, 3}), sig_of({4, 5})};
    check(s1 == want1, "после первого reduce три полные строки");
    check(eng.pruned() >= 1, "синглетон освобождён");
    const size_t bytes_before = eng.leaf_pool_bytes();
    std::printf("reduce#1: full=%zu pruned=%zu live=%zu pool=%zu B\n", f1.size(), eng.pruned(),
                eng.live_leaves(), bytes_before);

    // После уплотнения добавляем новые строки: индексы листьев должны
    // перенумероваться, а материалзация старых полных строк — не сломаться.
    batch.push_back(mk(7, {{300, 1}}));
    batch.push_back(mk(8, {{300, 1}}));
    eng.add_all(batch);
    eng.reduce();

    auto f2 = eng.full();
    auto s2 = signatures(f2);
    auto want2 = std::multiset<std::vector<i64>>{sig_of({1}), sig_of({2, 3}), sig_of({4, 5}),
                                                 sig_of({7, 8})};
    check(s2 == want2, "после второго reduce четыре полные строки");
    std::printf("reduce#2: full=%zu pruned=%zu live=%zu pool=%zu B (было %zu)\n", f2.size(),
                eng.pruned(), eng.live_leaves(), eng.leaf_pool_bytes(), bytes_before);

    // Повторный materialize не должен зависеть от состояния пулов.
    auto again = eng.full();
    check(signatures(again) == want2, "повторная материализация стабильна");

    // Асимметричный 1-RLP special-q: строки (q, r_lp) склеиваются по общему
    // r_lp в (q1, q2), а затем две такие строки дают полную по q1, q2.
    {
        FilterEngine sq;
        std::vector<Relation> b;
        b.push_back(mk(10, {{700, 1}}, {{alg_lp_key(101, 1), 1}}));
        b.push_back(mk(11, {{700, 1}}, {{alg_lp_key(103, 1), 1}}));
        b.push_back(mk(12, {{701, 1}}, {{alg_lp_key(101, 1), 1}}));
        b.push_back(mk(13, {{701, 1}}, {{alg_lp_key(103, 1), 1}}));
        sq.add_all(b);
        sq.reduce();
        auto sf = signatures(sq.full());
        auto sw = std::multiset<std::vector<i64>>{sig_of({10, 11, 12, 13})};
        check(sf == sw && sq.full_count() == 1,
              "цепочка (q1,r)+(q2,r) склеивается в полную строку");
        std::printf("rlp chain: full=%zu merged=%zu\n", sq.full_count(), sq.merged());
    }

    // --- 4. Графовый поиск циклов --------------------------------------
    // Строим граф из 10 000 рёбер: 4 посаженных цикла длин 3, 4, 6, 10 и
    // случайный рекурсивный лес из оставшихся 9 977 рёбер. Лес не содержит
    // циклов и после 2-core отсечения должен исчезнуть; все 4 цикла обязаны
    // склеиться в полные строки с правильной суммой показателей и без
    // несокращённых (нечётных) LP.
    {
        FilterEngine ge;
        std::vector<Relation> gb;
        std::vector<std::pair<u32, std::vector<i64>>> planted;
        u32 next_v = 100000;
        i64 next_a = 1;
        for (int len : {3, 4, 6, 10}) {
            std::vector<u32> vs;
            for (int i = 0; i < len; ++i)
                vs.push_back(next_v++);
            std::vector<i64> cycle_edges;
            for (int i = 0; i < len; ++i) {
                const u32 u = vs[static_cast<size_t>(i)];
                const u32 v = vs[static_cast<size_t>((i + 1) % len)];
                const i64 a = next_a++;
                gb.push_back(mk(a, {{u, 1}, {v, 1}}));
                cycle_edges.push_back(a);
            }
            planted.push_back({static_cast<u32>(len), cycle_edges});
        }
        // Случайный рекурсивный лес: каждое ребро соединяет новую вершину со
        // случайной предыдущей; рёбер ровно 9977.
        std::mt19937_64 rng(0x5eed1234ULL);
        const u32 tree_v0 = 1000000;
        const int tree_edges = 9977;
        for (int i = 1; i <= tree_edges; ++i) {
            const u32 u = tree_v0 + static_cast<u32>(i);
            const u32 v = tree_v0 + static_cast<u32>(rng() % static_cast<u64>(i));
            gb.push_back(mk(next_a++, {{u, 1}, {v, 1}}));
        }
        check(gb.size() == 10000, "граф 10 000 рёбер");
        ge.add_all(gb);
        ge.reduce();
        auto gf = ge.full();
        check(gf.size() == planted.size(), "найдены все посаженные циклы");
        // Проверяем каждую полную строку: это ровно один из циклов, а
        // показатели простых сложены (по одному уникальному rat_idx на ребро).
        std::multiset<std::vector<i64>> got_sigs;
        for (const auto &r : gf) {
            check(!relation_has_odd_lp(r), "в полной строке нет нечётных LP");
            for (const auto &e : r.lp_rat)
                check((e.second & 1u) == 0, "чётность rat LP сокращена");
            for (const auto &e : r.lp_alg)
                check((e.second & 1u) == 0, "чётность alg LP сокращена");
            // У всех рёбер цикла rat_idx={0} pow 1 и alg_idx={1} pow 1:
            // сумма показателей обязана равняться длине цикла.
            check(r.rat_idx.size() == 1 && r.rat_idx[0] == 0
                      && r.rat_pow.size() == 1
                      && r.rat_pow[0] == r.ab.size(),
                  "показатели rat сложены по длине цикла");
            check(r.alg_idx.size() == 1 && r.alg_idx[0] == 1
                      && r.alg_pow.size() == 1
                      && r.alg_pow[0] == r.ab.size(),
                  "показатели alg сложены по длине цикла");
            std::vector<i64> sig;
            for (const auto &ab : r.ab)
                sig.push_back(ab.first);
            std::sort(sig.begin(), sig.end());
            got_sigs.insert(sig);
        }
        for (const auto &pl : planted) {
            std::vector<i64> want = pl.second;
            std::sort(want.begin(), want.end());
            check(got_sigs.count(want) == 1, "цикл длины найден с теми же рёбрами");
        }
        std::printf("graph cycles: full=%zu merged=%zu\n", gf.size(), ge.merged());
    }

    // 1-LP листья на концах пути замыкаются через землю в полный цикл.
    {
        FilterEngine le;
        std::vector<Relation> lb;
        lb.push_back(mk(501, {{1001, 1}}));                  // лист в u
        lb.push_back(mk(502, {{1001, 1}, {1002, 1}}));       // путь u-v
        lb.push_back(mk(503, {{1002, 1}, {1003, 1}}));       // путь v-w
        lb.push_back(mk(504, {{1003, 1}}));                  // лист в w
        le.add_all(lb);
        le.reduce();
        auto lf = le.full();
        check(lf.size() == 1, "1-LP листья замыкают путь в полный цикл");
        if (lf.size() == 1) {
            check(!relation_has_odd_lp(lf[0]), "цикл с листьями сократил все LP");
            check(signatures(lf) == std::multiset<std::vector<i64>>{sig_of({501, 502, 503, 504})},
                  "в цикле с листьями все четыре строки");
        }
    }

    std::printf(fails ? "ТЕСТ ПРОВАЛЕН (%d)\n" : "ТЕСТ ПРОЙДЕН\n", fails);
    return fails ? 1 : 0;
}
