#pragma once

// ---------------------------------------------------------------------------
// gnfs/filter.hpp — фильтрация больших простых (до 2 LP на сторону).
//
// Соотношение из решета содержит до двух больших простых на каждой стороне.
// Такие строки нельзя класть в матрицу Гаусса напрямую: столбцы больших
// простых сделали бы её в разы больше и плотнее. Вместо этого строки
// складываются между собой по общим большим простым, пока больших простых
// не останется вовсе (чётные степени сокращаются при сложении).
//
// Фильтр потоковый (FilterEngine): соотношения добавляются порциями, после
// каждой порции выполняется попарная склейка по «лёгкому» LP (min degree) до
// тех пор, пока есть LP со степенью ≥ 2.
//
// Склейка НЕ пересчитывает содержимое строки: строка хранится как узел дерева
// склеек (лист — исходное соотношение). Полная строка материализуется один раз
// в конце, поэтому фильтрация остаётся почти линейной по числу соотношений.
// ---------------------------------------------------------------------------

#include "relation.hpp"

#include <algorithm>
#include <deque>
#include <queue>
#include <optional>
#include <unordered_map>
#include <unordered_set>

namespace bignum::gnfs {

// LP-идентификатор: у рациональной стороны — само простое (бит 63 свободен),
// у алгебраической — ключ идеала (q, s) с установленным старшим битом.
inline u64 lp_id(u32 value, bool alg)
{
    return (static_cast<u64>(value) << 1) | (alg ? 1u : 0u);
}

inline u64 lp_id_alg(u64 key) { return (1ULL << 63) | key; }

inline bool relation_has_odd_lp(const Relation &r)
{
    for (const auto &e : r.lp_rat)
        if (e.second & 1u)
            return true;
    for (const auto &e : r.lp_alg)
        if (e.second & 1u)
            return true;
    return false;
}

// Список LP с нечётной степенью (по возрастанию).
inline void relation_odd_lps(const Relation &r, std::vector<u64> &out)
{
    out.clear();
    for (const auto &e : r.lp_rat)
        if (e.second & 1u)
            out.push_back(lp_id(e.first, false));
    for (const auto &e : r.lp_alg)
        if (e.second & 1u)
            out.push_back(lp_id_alg(e.first));
    std::sort(out.begin(), out.end());
}

// Симметрическая разность двух отсортированных списков.
inline void xor_lists(const std::vector<u64> &a, const std::vector<u64> &b,
                      std::vector<u64> &out)
{
    out.clear();
    out.reserve(a.size() + b.size());
    size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i] < b[j]) {
            out.push_back(a[i++]);
        } else if (b[j] < a[i]) {
            out.push_back(b[j++]);
        } else {
            ++i;
            ++j;
        }
    }
    while (i < a.size())
        out.push_back(a[i++]);
    while (j < b.size())
        out.push_back(b[j++]);
}

struct FilterResult
{
    std::vector<Relation> full;      // соотношения без больших простых
    size_t input = 0;                // подано на вход
    size_t after_singletons = 0;     // сколько строк осталось живыми
    size_t merged_rows = 0;          // сколько склеек выполнено
    size_t lps = 0;                  // LP-столбцов
};

// Потоковый фильтр больших простых.
class FilterEngine
{
public:
    void add(Relation &&r)
    {
        ++m_input;
        relation_odd_lps(r, m_lps_buf);
        const i32 leaf = static_cast<i32>(m_leaf.size());
        m_leaf.push_back(std::move(r));
        if (m_lps_buf.empty()) {
            m_full_rows.push_back(-1 - leaf); // полноценный лист дерева
            return;
        }
        const u32 id = static_cast<u32>(m_row_lps.size());
        m_row_lps.push_back(m_lps_buf);
        m_row_node.push_back(-1 - leaf); // лист
        m_alive.push_back(1);
        for (u64 k : m_lps_buf) {
            auto &lst = m_adj[k];
            lst.push_back(id);
            if (lst.size() >= 2 && !m_in_heap.count(k))
                push_lp(k);
        }
    }

    void add_all(std::vector<Relation> &batch)
    {
        for (auto &r : batch)
            add(std::move(r));
        batch.clear();
    }

    // Выполнить склейки до стабилизации.
    void reduce()
    {
        for (auto &kv : m_adj) {
            if (kv.second.size() < 2 || m_in_heap.count(kv.first))
                continue;
            m_in_heap.insert(kv.first);
            m_heap.push({static_cast<u32>(kv.second.size()), kv.first});
        }
        work();
    }

    // Полные строки (материализуются по требованию).
    std::vector<Relation> full()
    {
        std::vector<Relation> out;
        out.reserve(m_full_rows.size());
        for (i32 leaf : m_full_rows)
            out.push_back(materialize(leaf));
        return out;
    }

    size_t full_count() const { return m_full_rows.size(); }
    size_t input() const { return m_input; }
    size_t merged() const { return m_merged; }
    size_t lp_columns() const { return m_adj.size(); }
    size_t alive() const { return m_alive_hint; }

    FilterResult result()
    {
        FilterResult r;
        r.input = m_input;
        r.after_singletons = m_alive_hint;
        r.merged_rows = m_merged;
        r.lps = m_adj.size();
        r.full = full();
        return r;
    }

private:
    using i32 = std::int32_t;
    // Строки тяжелее этого порога дальше не склеиваются: они почти наверняка
    // не станут полными, а цепочки склеек от них растут неограниченно.
    static constexpr size_t kMaxRowLps = 48;

    std::vector<Relation> m_leaf;             // исходные соотношения
    std::vector<i32> m_row_node;              // строка -> узел дерева склеек
    std::vector<std::vector<u64>> m_row_lps;  // строка -> LP с нечётной степенью
    std::vector<char> m_alive;                // строка ещё не склеена
    std::vector<std::pair<i32, i32>> m_nodes; // внутренние узлы (a,b)
    std::vector<i32> m_full_rows;             // узлы полных строк

    std::unordered_map<u64, std::deque<u32>> m_adj;
    std::unordered_set<u64> m_in_heap;
    using Item = std::pair<u32, u64>;
    std::priority_queue<Item, std::vector<Item>, std::greater<Item>> m_heap;

    void push_lp(u64 k)
    {
        m_in_heap.insert(k);
        m_heap.push({static_cast<u32>(m_adj[k].size()), k});
    }
    std::vector<u64> m_lps_buf, m_merged_buf;
    size_t m_input = 0;
    size_t m_merged = 0;
    size_t m_alive_hint = 0;

    // Развернуть дерево склеек в готовое соотношение.
    Relation materialize(i32 node) const
    {
        std::vector<i32> stack;
        std::vector<const Relation *> leaves;
        stack.push_back(node);
        while (!stack.empty()) {
            const i32 n = stack.back();
            stack.pop_back();
            if (n < 0) {
                leaves.push_back(&m_leaf[static_cast<size_t>(-1 - n)]);
            } else {
                const auto &nd = m_nodes[static_cast<size_t>(n)];
                stack.push_back(nd.first);
                stack.push_back(nd.second);
            }
        }
        if (leaves.empty())
            return Relation{};
        Relation out = *leaves[0];
        for (size_t i = 1; i < leaves.size(); ++i)
            out = merge_relations(out, *leaves[i]);
        return out;
    }

    void work()
    {
        while (!m_heap.empty() && !stop_requested()) {
            const Item top = m_heap.top();
            m_heap.pop();
            m_in_heap.erase(top.second);
            auto it = m_adj.find(top.second);
            if (it == m_adj.end())
                continue;

            // Берём две первые живые строки. Мёртвые удаляем из начала
            // очереди, а взятые r1/r2 после склейки умрут, поэтому их можно
            // удалить окончательно — просмотр остаётся амортизированно O(1).
            auto choose = [&](std::deque<u32> &dq) -> std::optional<u32> {
                while (!dq.empty()) {
                    const u32 id = dq.front();
                    dq.pop_front();
                    if (!m_alive[id] || m_row_lps[id].size() > kMaxRowLps)
                        continue;
                    return id;
                }
                return std::nullopt;
            };
            auto &dq = it->second;
            const auto c1 = choose(dq);
            if (!c1)
                continue;
            const u32 r1 = *c1;
            const auto c2 = choose(dq);
            if (!c2) {
                dq.push_front(r1);
                continue;
            }
            const u32 r2 = *c2;

            xor_lists(m_row_lps[r1], m_row_lps[r2], m_merged_buf);
            const i32 node = static_cast<i32>(m_nodes.size());
            m_nodes.push_back({m_row_node[r1], m_row_node[r2]});
            m_alive[r1] = 0;
            m_alive[r2] = 0;
            ++m_merged;

            if (m_merged_buf.empty()) {
                m_full_rows.push_back(node);
                continue;
            }

            const u32 id = static_cast<u32>(m_row_lps.size());
            m_row_lps.push_back(m_merged_buf);
            m_row_node.push_back(node);
            m_alive.push_back(1);
            for (u64 k : m_merged_buf) {
                auto &lst = m_adj[k];
                lst.push_back(id);
                if (lst.size() >= 2 && !m_in_heap.count(k))
                    push_lp(k);
            }
        }

        size_t alive = 0;
        for (char a : m_alive)
            alive += a ? 1 : 0;
        m_alive_hint = alive;
    }
};

// Однократная фильтрация (для тестов и разовых вызовов).
inline FilterResult filter_relations(std::vector<Relation> &&raw,
                                     std::function<void(const std::string &)> status_cb)
{
    FilterEngine eng;
    eng.add_all(raw);
    eng.reduce();
    FilterResult res = eng.result();
    if (status_cb) {
        status_cb("GNFS: фильтрация: " + std::to_string(res.input) + " -> полных "
                  + std::to_string(res.full.size()) + " (LP-столбцов "
                  + std::to_string(res.lps) + ", склеек "
                  + std::to_string(res.merged_rows) + ")");
    }
    return res;
}

} // namespace bignum::gnfs
