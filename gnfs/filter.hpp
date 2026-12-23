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
#include <cstdlib>
#include <limits>
#include <queue>
#include <optional>

namespace bignum::gnfs {

// LP-идентификатор вершины графа: у рациональной стороны — само простое
// (бит 63 свободен), у алгебраической — ключ идеала (q, s) с установленным
// старшим битом (см. ТЗ этапа 10).
inline u64 lp_id_alg(u64 key) { return (1ULL << 63) | key; }

inline u64 lp_id(u32 value, bool alg)
{
    return alg ? lp_id_alg(value) : static_cast<u64>(value);
}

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
inline void xor_lists(const u64 *a, size_t na, const u64 *b, size_t nb,
                      std::vector<u64> &out)
{
    out.clear();
    out.reserve(na + nb);
    size_t i = 0, j = 0;
    while (i < na && j < nb) {
        if (a[i] < b[j]) {
            out.push_back(a[i++]);
        } else if (b[j] < a[i]) {
            out.push_back(b[j++]);
        } else {
            ++i;
            ++j;
        }
    }
    while (i < na)
        out.push_back(a[i++]);
    while (j < nb)
        out.push_back(b[j++]);
}

// ---------------------------------------------------------------------------
// Индекс больших простых: ключ -> список ещё не склеенных строк.
//
// Изначально это был unordered_map<u64, std::deque<u32>>, но на миллионах
// ключей он стоил ~1.2 с ТОЛЬКО на разрушение: миллионы отдельных free()
// перегружают консолидацию кучи glibc, из-за чего «Стоп» срабатывал с
// задержкой. Здесь всё лежит в нескольких плоских массивах:
//   * ключи — открытая таблица с линейным пробированием (ключи только
//     добавляются, поэтому номер слота никогда не меняется);
//   * списки — односвязные индексные списки в общем пуле узлов; у каждого
//     списка хранится голова, хвост и длина.
// Разрушение — несколько больших free(), обход — последовательный по памяти.
// ---------------------------------------------------------------------------
class LpAdj
{
public:
    static constexpr u32 npos = 0xFFFFFFFFu;

    // Число ключей (столбцов LP).
    size_t keys() const { return m_keys.size(); }
    u32 len(u32 slot) const { return m_cnt[slot]; }

    // Слот ключа или npos, если ключа ещё нет.
    u32 find(u64 key) const
    {
        if (m_index.empty())
            return npos;
        const size_t mask = m_index.size() - 1;
        size_t pos = hash(key) & mask;
        for (;;) {
            const u32 slot = m_index[pos];
            if (slot == npos)
                return npos;
            if (m_keys[slot] == key)
                return slot;
            pos = (pos + 1) & mask;
        }
    }

    // Добавить строку в конец списка ключа (создаёт ключ при необходимости).
    // Возвращает слот и длину списка после добавления.
    void push_back(u64 key, u32 value, u32 &slot, u32 &new_len)
    {
        slot = find(key);
        if (slot == npos) {
            if ((m_keys.size() + 1) * 2 > m_index.size())
                rehash(m_index.empty() ? 16 : m_index.size() * 2);
            slot = static_cast<u32>(m_keys.size());
            m_keys.push_back(key);
            m_head.push_back(npos);
            m_tail.push_back(npos);
            m_cnt.push_back(0);
            m_heap_flag.push_back(0);
            insert_slot(key, slot);
        }
        const u32 node = alloc_node();
        m_val[node] = value;
        m_next[node] = npos;
        if (m_tail[slot] == npos)
            m_head[slot] = node;
        else
            m_next[m_tail[slot]] = node;
        m_tail[slot] = node;
        new_len = ++m_cnt[slot];
    }

    u32 front(u32 slot) const { return m_val[m_head[slot]]; }

    void pop_front(u32 slot)
    {
        const u32 node = m_head[slot];
        m_head[slot] = m_next[node];
        if (m_head[slot] == npos)
            m_tail[slot] = npos;
        --m_cnt[slot];
        free_node(node);
    }

    // Вернуть строку в начало списка (нужно, когда второй живой строки нет).
    void push_front(u32 slot, u32 value)
    {
        const u32 node = alloc_node();
        m_val[node] = value;
        m_next[node] = m_head[slot];
        m_head[slot] = node;
        if (m_tail[slot] == npos)
            m_tail[slot] = node;
        ++m_cnt[slot];
    }

    // Флажок «ключ уже в приоритетной очереди» — вместо unordered_set<u64>.
    bool in_heap(u32 slot) const { return m_heap_flag[slot] != 0; }
    void set_in_heap(u32 slot) { m_heap_flag[slot] = 1; }
    void clear_in_heap(u32 slot) { m_heap_flag[slot] = 0; }

private:
    std::vector<u64> m_keys;             // слот -> ключ
    std::vector<u32> m_index;            // открытая таблица: слот или npos
    std::vector<u32> m_head, m_tail;     // слот -> первый/последний узел
    std::vector<u32> m_cnt;              // слот -> длина списка
    std::vector<char> m_heap_flag;       // слот -> ключ в очереди
    std::vector<u32> m_val, m_next;      // пул узлов: значение и следующий
    std::vector<u32> m_free;             // освобождённые узлы (для повторного использования)

    static size_t hash(u64 key)
    {
        key ^= key >> 33;
        key *= 0xff51afd7ed558ccdULL;
        key ^= key >> 33;
        key *= 0xc4ceb9fe1a85ec53ULL;
        key ^= key >> 33;
        return static_cast<size_t>(key);
    }

    void insert_slot(u64 key, u32 slot)
    {
        const size_t mask = m_index.size() - 1;
        size_t pos = hash(key) & mask;
        while (m_index[pos] != npos)
            pos = (pos + 1) & mask;
        m_index[pos] = slot;
    }

    void rehash(size_t want)
    {
        m_index.assign(want, npos);
        for (u32 slot = 0; slot < m_keys.size(); ++slot)
            insert_slot(m_keys[slot], slot);
    }

    u32 alloc_node()
    {
        if (!m_free.empty()) {
            const u32 node = m_free.back();
            m_free.pop_back();
            return node;
        }
        m_val.push_back(0);
        m_next.push_back(npos);
        return static_cast<u32>(m_val.size() - 1);
    }

    void free_node(u32 node)
    {
        // Узел переиспользуется при следующем добавлении: длина пула
        // ограничена числом живых элементов, как у deque.
        m_free.push_back(node);
    }
};

struct FilterResult
{
    std::vector<Relation> full;      // соотношения без больших простых
    size_t input = 0;                // подано на вход
    size_t after_singletons = 0;     // сколько строк осталось живыми
    size_t merged_rows = 0;          // сколько склеек выполнено
    size_t lps = 0;                  // LP-столбцов
};

// Потоковый фильтр больших простых.
//
// Исходные соотношения (листья дерева склеек) хранятся НЕ как vector<Relation>:
// у Relation семь векторов (168 байт одних заголовков), и на 16 млн строк это
// 2.8 ГБ только на пустые структуры плюс сотни миллионов мелких блоков в куче.
// Здесь всё лежит в плоском CSR-пуле: по одному общему массиву на каждый вид
// данных и компактная запись LeafEntry со смещением и длиной (32 байта).
// Мёртвые листья (синглетоны) зануляются и не материализуются, а когда их
// становится больше половины, пулы уплотняются — память пропорциональна числу
// ЖИВЫХ строк, а не числу просмотренных. Деструктор сводится к нескольким
// большим free(), без обхода миллионов отдельных векторов.
class FilterEngine
{
public:
    void add(Relation &&r)
    {
        ++m_input;
        relation_odd_lps(r, m_lps_buf);
        if (m_lps_buf.empty()) {
            // Сразу полная строка: лист хранить незачем.
            m_full_rows.push_back(std::move(r));
            return;
        }
        const i32 leaf = static_cast<i32>(add_leaf(r));
        const u32 id = static_cast<u32>(m_lps_off.size());
        append_row_lps(m_lps_buf);
        m_row_node.push_back(-1 - leaf); // лист
        m_alive.push_back(1);
        ++m_alive_hint;
        m_is_leaf.push_back(1);
        m_row_weight.push_back(static_cast<u32>(
            r.rat_idx.size() + r.alg_idx.size() + r.ab.size() + 1));
        for (u64 k : m_lps_buf) {
            u32 slot = 0, n = 0;
            m_adj.push_back(k, id, slot, n);
            if (n >= 2 && !m_adj.in_heap(slot))
                push_lp(slot, n);
        }
    }

    void add_all(std::vector<Relation> &batch)
    {
        for (size_t i = 0; i < batch.size(); ++i) {
            // Порция сырых соотношений может быть в миллионы строк: без
            // проверки здесь стоп ждёт конца порции.
            if ((i & 0xFFF) == 0 && stop_requested())
                break;
            add(std::move(batch[i]));
        }
        batch.clear();
    }

    // Выполнить склейки до стабилизации.
    void reduce()
    {
        const size_t total = m_adj.keys();
        for (size_t slot = 0; slot < total; ++slot) {
            if ((slot & 0xFFF) == 0 && stop_requested())
                break;
            const u32 len = m_adj.len(static_cast<u32>(slot));
            if (len < 2 || m_adj.in_heap(static_cast<u32>(slot)))
                continue;
            push_lp(static_cast<u32>(slot), len);
        }
        // Графовый поиск циклов: находим фундаментальные циклы в 2-ядере
        // графа больших простых (включая висячие 1-LP листья через общую
        // вершину-землю) и материализуем их в полные строки. Попарная жадная
        // склейка ниже остаётся для гиперрёбер (>2 LP) и остатка.
        find_cycles(24);
        // Жадная склейка нужна только для гиперрёбер (>2 LP): строки с 0..2 LP
        // полностью обрабатываются графовым поиском циклов. Не запускаем
        // work() на миллионах обычных 1/2-LP строк special-q, иначе он снова
        // строит длинные цепочки и дублирует рёбра в пуле.
        if (m_has_live_hyper)
            work();
        // После склеек часть соотношений стала бесполезной (LP без пары).
        // Освобождаем их под порогом: на миллионах сырых строк это гигабайты.
        // Порог нужен потому, что синглетон может дождаться пары в следующей
        // порции решета — рвём его только при нехватке памяти.
        if (m_leaf.size() >= prunable_leaves())
            m_pruned_total += prune_singletons();
        // Пулы плоские и пополняются в конец, поэтому зануления листа память не
        // возвращает. Когда мёртвых больше половины, уплотняем: иначе к концу
        // 200-битного прогона накапливаются все 16 млн просмотренных строк.
        // Порог переопределяется GNFS_COMPACT_AT (для замеров и тестов).
        if (m_leaf.size() >= compact_at() && m_live_leaves * 2 < m_leaf.size())
            compact();
    }

    // Графовый поиск циклов среди живых строк с 1 или 2 нечётными LP.
    // Вершины — LP-ключи (0 — общая вершина-«земля» для 1-LP листьев),
    // рёбра — строки. Алгоритм:
    //   1) 2-core pruning: очередь вершин степени 1 удаляет все листья;
    //   2) остовный лес (DSU) по рёбрам в порядке возрастания веса строки;
    //   3) для каждой хорды ищем путь в дереве подъёмом к LCA и, если длина
    //      цикла <= max_cycle_len, склеиваем строки цикла в полную.
    // Возвращает число материализованных циклов.
    size_t find_cycles(size_t max_cycle_len = 24)
    {
        if (max_cycle_len < 2 || stop_requested())
            return 0;

        struct GEdge
        {
            u32 u, v;
            u32 row;
            u32 weight;
        };
        std::vector<GEdge> edges;
        if (m_alive_hint > 0)
            edges.reserve(m_alive_hint);
        std::vector<u32> slot_to_v(m_adj.keys(), 0xFFFFFFFFu);
        std::vector<u32> deg;
        std::vector<u32> pending_leaf;
        deg.push_back(0); // вершина 0 — земля для 1-LP листьев
        pending_leaf.push_back(0xFFFFFFFFu);
        u32 nv = 1;

        auto get_v = [&](u64 key) -> u32 {
            const u32 slot = m_adj.find(key);
            if (slot == LpAdj::npos)
                return 0xFFFFFFFFu;
            u32 &v = slot_to_v[slot];
            if (v == 0xFFFFFFFFu) {
                v = nv++;
                deg.push_back(0);
                pending_leaf.push_back(0xFFFFFFFFu);
            }
            return v;
        };

        const u32 rows_total = static_cast<u32>(m_row_node.size());
        size_t live_count = 0;
        size_t consumed_rows = 0;
        size_t cycles = 0;
        m_has_live_hyper = false;
        for (u32 id = 0; id < rows_total; ++id) {
            if ((id & 0xFFFu) == 0 && stop_requested())
                return 0;
            if (!m_alive[id])
                continue;
            ++live_count;
            const u32 nl = row_lps_size(id);
            if (nl > 2) {
                m_has_live_hyper = true;
                continue;
            }
            if (nl != 1 && nl != 2)
                continue;
            const u64 *lp = row_lps_ptr(id);
            const u32 u = get_v(lp[0]);
            if (u == 0xFFFFFFFFu)
                continue;
            if (nl == 1) {
                // Две 1-LP строки в одной вершине сразу дают полную строку
                // (цикл длины 2 через землю). Забираем такие пары здесь, чтобы
                // не терять их из-за общего дерева с землёй.
                const u32 other = pending_leaf[u];
                if (other == 0xFFFFFFFFu) {
                    pending_leaf[u] = id;
                    continue;
                }
                pending_leaf[u] = 0xFFFFFFFFu;
                const i32 node = static_cast<i32>(m_nodes.size());
                m_nodes.push_back({m_row_node[other], m_row_node[id]});
                m_alive[other] = 0;
                m_is_leaf[other] = 0;
                m_alive[id] = 0;
                m_is_leaf[id] = 0;
                consumed_rows += 2;
                ++m_merged;
                m_full_rows.push_back(materialize_release(node));
                ++cycles;
                continue;
            }
            const u32 v = get_v(lp[1]);
            if (v == 0xFFFFFFFFu || v == u)
                continue;
            const u32 w = (id < m_row_weight.size()) ? m_row_weight[id] : 1u;
            edges.push_back({u, v, id, w});
            ++deg[u];
            ++deg[v];
        }
        // Незакрытые 1-LP листья (не более одного на вершину) снова связываем с
        // землёй: путь между двумя такими вершинами замкнёт их в цикл.
        for (u32 v = 1; v < nv; ++v) {
            const u32 id = pending_leaf[v];
            if (id == 0xFFFFFFFFu)
                continue;
            const u32 w = (id < m_row_weight.size()) ? m_row_weight[id] : 1u;
            edges.push_back({v, 0, id, w});
            ++deg[v];
            ++deg[0];
        }
        if (edges.empty()) {
            m_alive_hint = (live_count > consumed_rows) ? (live_count - consumed_rows) : 0;
            return cycles;
        }

        const u32 V = nv;
        const size_t E = edges.size();
        std::vector<u32> off(static_cast<size_t>(V) + 1, 0);
        for (u32 v = 0; v < V; ++v)
            off[v + 1] = off[v] + deg[v];
        std::vector<u32> adj(2 * E);
        std::vector<u32> cur = off;
        for (u32 ei = 0; ei < E; ++ei) {
            adj[cur[edges[ei].u]++] = ei;
            adj[cur[edges[ei].v]++] = ei;
        }

        // --- 2-core pruning -------------------------------------------------
        std::vector<char> alive_edge(E, 1);
        std::queue<u32> queue;
        for (u32 v = 0; v < V; ++v)
            if (deg[v] == 1)
                queue.push(v);
        while (!queue.empty()) {
            const u32 v = queue.front();
            queue.pop();
            if (deg[v] != 1)
                continue;
            u32 found = 0xFFFFFFFFu;
            for (u32 k = off[v]; k < off[v + 1]; ++k) {
                if (alive_edge[adj[k]]) {
                    found = adj[k];
                    break;
                }
            }
            if (found == 0xFFFFFFFFu)
                continue;
            alive_edge[found] = 0;
            const GEdge &e = edges[found];
            if (deg[e.u] > 0)
                --deg[e.u];
            if (deg[e.v] > 0)
                --deg[e.v];
            if (deg[e.u] == 1)
                queue.push(e.u);
            if (deg[e.v] == 1)
                queue.push(e.v);
        }
        std::vector<u32> alive_ids;
        alive_ids.reserve(E);
        for (u32 ei = 0; ei < E; ++ei)
            if (alive_edge[ei])
                alive_ids.push_back(ei);
        std::vector<u32>().swap(adj);
        std::vector<u32>().swap(off);
        std::vector<u32>().swap(cur);
        std::vector<u32>().swap(deg);
        if (alive_ids.empty()) {
            m_alive_hint = (live_count > consumed_rows) ? (live_count - consumed_rows) : 0;
            return cycles;
        }

        // Приоритет остову — более разреженные исходные строки.
        std::sort(alive_ids.begin(), alive_ids.end(), [&](u32 a, u32 b) {
            if (edges[a].weight != edges[b].weight)
                return edges[a].weight < edges[b].weight;
            return edges[a].row < edges[b].row;
        });

        // --- остовный лес (DSU) --------------------------------------------
        std::vector<u32> dsu(V);
        std::vector<u8> rankv(V, 0);
        for (u32 v = 0; v < V; ++v)
            dsu[v] = v;
        auto dfind = [&](u32 x) {
            while (dsu[x] != x) {
                dsu[x] = dsu[dsu[x]];
                x = dsu[x];
            }
            return x;
        };
        std::vector<u32> tree_ids, chord_ids;
        tree_ids.reserve(V > 0 ? V - 1 : 0);
        for (u32 ei : alive_ids) {
            u32 a = dfind(edges[ei].u);
            u32 b = dfind(edges[ei].v);
            if (a != b) {
                if (rankv[a] < rankv[b])
                    std::swap(a, b);
                dsu[b] = a;
                if (rankv[a] == rankv[b])
                    ++rankv[a];
                tree_ids.push_back(ei);
            } else {
                chord_ids.push_back(ei);
            }
        }
        std::vector<u32>().swap(dsu);
        std::vector<u8>().swap(rankv);
        if (chord_ids.empty() || tree_ids.empty()) {
            m_alive_hint = (live_count > consumed_rows) ? (live_count - consumed_rows) : 0;
            return cycles;
        }

        // --- дерево и пути к LCA -------------------------------------------
        const size_t T = tree_ids.size();
        std::vector<u32> toff(static_cast<size_t>(V) + 1, 0);
        for (u32 ei : tree_ids) {
            ++toff[edges[ei].u + 1];
            ++toff[edges[ei].v + 1];
        }
        for (u32 v = 0; v < V; ++v)
            toff[v + 1] += toff[v];
        std::vector<u32> tadj(2 * T);
        std::vector<u32> tcur = toff;
        for (u32 ei : tree_ids) {
            tadj[tcur[edges[ei].u]++] = ei;
            tadj[tcur[edges[ei].v]++] = ei;
        }
        std::vector<u32>().swap(tcur);

        constexpr u32 kNone = 0xFFFFFFFFu;
        std::vector<u32> parent(V, kNone), depth(V, 0), pedge(V, kNone);
        std::vector<u32> stack;
        stack.reserve(V);
        for (u32 root = 0; root < V; ++root) {
            if (parent[root] != kNone || toff[root] == toff[root + 1])
                continue;
            parent[root] = root;
            depth[root] = 0;
            stack.push_back(root);
            while (!stack.empty()) {
                const u32 x = stack.back();
                stack.pop_back();
                for (u32 k = toff[x]; k < toff[x + 1]; ++k) {
                    const u32 ei = tadj[k];
                    const u32 y = (edges[ei].u == x) ? edges[ei].v : edges[ei].u;
                    if (parent[y] == kNone) {
                        parent[y] = x;
                        depth[y] = depth[x] + 1;
                        pedge[y] = ei;
                        stack.push_back(y);
                    }
                }
            }
        }

        // --- фундаментальные циклы по хордам --------------------------------
        std::vector<u32> path_rows;
        path_rows.reserve(max_cycle_len + 1);
        for (u32 ei : chord_ids) {
            if ((cycles & 0xFFu) == 0 && stop_requested())
                break;
            const GEdge &ce = edges[ei];
            if (!m_alive[ce.row])
                continue;
            u32 a = ce.u, b = ce.v;
            if (parent[a] == kNone || parent[b] == kNone)
                continue;
            path_rows.clear();
            path_rows.push_back(ce.row);
            bool ok = true;
            while (a != b) {
                if (path_rows.size() >= max_cycle_len) {
                    ok = false; // путь + хорда длиннее лимита
                    break;
                }
                if (depth[a] >= depth[b]) {
                    if (parent[a] == a) {
                        ok = false;
                        break;
                    }
                    const u32 pe = pedge[a];
                    const u32 row = edges[pe].row;
                    if (!m_alive[row]) {
                        ok = false;
                        break;
                    }
                    path_rows.push_back(row);
                    a = parent[a];
                } else {
                    if (parent[b] == b) {
                        ok = false;
                        break;
                    }
                    const u32 pe = pedge[b];
                    const u32 row = edges[pe].row;
                    if (!m_alive[row]) {
                        ok = false;
                        break;
                    }
                    path_rows.push_back(row);
                    b = parent[b];
                }
            }
            if (!ok || path_rows.size() < 2)
                continue;

            i32 root = m_row_node[path_rows[0]];
            for (size_t k = 1; k < path_rows.size(); ++k) {
                const i32 right = m_row_node[path_rows[k]];
                const i32 idx = static_cast<i32>(m_nodes.size());
                m_nodes.push_back({root, right});
                root = idx;
            }
            for (u32 row : path_rows) {
                m_alive[row] = 0;
                m_is_leaf[row] = 0;
            }
            consumed_rows += path_rows.size();
            m_merged += path_rows.size() - 1;
            m_full_rows.push_back(materialize_release(root));
            ++cycles;
        }
        m_alive_hint = (live_count > consumed_rows) ? (live_count - consumed_rows) : 0;
        return cycles;
    }

    // Освободить память «синглетонов».
    //
    // Если LP встречается ровно в одной живой строке, пары для него нет и
    // строка уже не станет полной. В матрицу такие строки не попадают, но их
    // исходные соотношения (показатели и пары a,b) занимали пул. Помечаем
    // строку мёртвой и освобождаем лист.
    //
    // Трогаем только листья (m_is_leaf): на строки, полученные склейкой,
    // ссылается дерево склеек (m_nodes), и очищать их нельзя.
    size_t prune_singletons()
    {
        size_t freed = 0;
        const size_t total = m_adj.keys();
        for (size_t slot = 0; slot < total; ++slot) {
            if ((slot & 0xFFF) == 0 && stop_requested())
                break;
            if (m_adj.len(static_cast<u32>(slot)) != 1)
                continue;
            const u32 id = m_adj.front(static_cast<u32>(slot));
            if (!m_alive[id] || !m_is_leaf[id])
                continue;
            m_alive[id] = 0;
            m_is_leaf[id] = 0;
            free_leaf(static_cast<u32>(-1 - m_row_node[id]));
            ++freed;
        }
        m_alive_hint = (m_alive_hint > freed) ? m_alive_hint - freed : 0;
        return freed;
    }

    // Полные строки. Материализуются сразу при склейке (см. work()), поэтому
    // здесь достаточно вернуть ссылку — копия на 138 тыс. строк стоила бы
    // сотни мегабайт.
    const std::vector<Relation> &full() const { return m_full_rows; }

    size_t full_count() const { return m_full_rows.size(); }
    size_t input() const { return m_input; }
    size_t merged() const { return m_merged; }
    size_t lp_columns() const { return m_adj.keys(); }
    size_t alive() const { return m_alive_hint; }
    size_t pruned() const { return m_pruned_total; }
    size_t live_leaves() const { return m_live_leaves; }
    // Сколько байт занимают пулы листьев (для диагностики памяти).
    size_t leaf_pool_bytes() const
    {
        return m_leaf.size() * sizeof(LeafEntry) + m_idx_pool.size() * sizeof(u32)
               + m_pow_pool.size() * sizeof(u16) + m_lpr_pool.size() * sizeof(m_lpr_pool[0])
               + m_lpa_pool.size() * sizeof(m_lpa_pool[0])
               + m_ab_pool.size() * sizeof(m_ab_pool[0]);
    }

    // Порог, после которого начинаем рвать синглетоны: память важнее пары,
    // которая может прийти со следующей порцией решета. Переопределяется
    // GNFS_PRUNE_AT (для замеров и тестов).
    static size_t prunable_leaves()
    {
        static const size_t v = [] {
            if (const char *s = std::getenv("GNFS_PRUNE_AT"))
                return static_cast<size_t>(std::strtoull(s, nullptr, 10));
            return size_t{4000000};
        }();
        return v;
    }

    // Порог включения уплотнения пулов (по умолчанию 2^20 листьев).
    static size_t compact_at()
    {
        static const size_t v = [] {
            if (const char *s = std::getenv("GNFS_COMPACT_AT"))
                return static_cast<size_t>(std::strtoull(s, nullptr, 10));
            return size_t{1} << 20;
        }();
        return v;
    }

    FilterResult result()
    {
        FilterResult r;
        r.input = m_input;
        r.after_singletons = m_alive_hint;
        r.merged_rows = m_merged;
        r.lps = m_adj.keys();
        r.full = full();
        return r;
    }

private:
    using i32 = std::int32_t;
    // Строки тяжелее этого порога дальше не склеиваются: они почти наверняка
    // не станут полными, а цепочки склеек от них растут неограниченно.
    static constexpr size_t kMaxRowLps = 48;

    static constexpr u32 kLeafDead = 0xFFFFFFFFu;
    static constexpr i32 kDeadNode = std::numeric_limits<i32>::min();
    static constexpr u16 kLeafOccupied = 4;

    // Плоская запись листа: смещение и длина в общих пулах.
    //   0 — rat_idx/rat_pow, 1 — alg_idx/alg_pow, 2 — lp_rat, 3 — lp_alg, 4 — ab.
    // Смещения показателей совпадают со смещениями индексов: массивы
    // пополняются синхронно, просто лежат в разных пулах (u32 и u16).
    struct LeafEntry
    {
        u32 off[5];
        u16 len[5];
        u16 flags; // бит 0 — rat_neg, бит 1 — alg_neg, бит 2 — лист жив
    };

    std::vector<LeafEntry> m_leaf;             // плоские записи исходных строк
    std::vector<u32> m_idx_pool;               // rat_idx и alg_idx
    std::vector<u16> m_pow_pool;               // rat_pow и alg_pow
    std::vector<std::pair<u32, u16>> m_lpr_pool;
    std::vector<std::pair<u64, u16>> m_lpa_pool;
    std::vector<std::pair<i64, u32>> m_ab_pool;
    size_t m_live_leaves = 0;

    std::vector<i32> m_row_node;              // строка -> узел дерева склеек
    // LP с нечётной степенью: строки лежат подряд в одном пуле (CSR-вид),
    // m_lps_off/m_lps_len — смещение и длина списка строки. Плоское хранение
    // вместо vector<vector<u64>> убирает миллионы мелких free() при остановке.
    std::vector<u64> m_lps_pool;
    std::vector<u32> m_lps_off, m_lps_len;
    std::vector<char> m_alive;                // строка ещё не склеена
    std::vector<char> m_is_leaf;              // строка — исходное соотношение
    std::vector<u32> m_row_weight;            // приблизительный вес строки (ненулевых)
    bool m_has_live_hyper = false;            // есть живые строки с >2 LP
    std::vector<std::pair<i32, i32>> m_nodes; // внутренние узлы (a,b)
    std::vector<Relation> m_full_rows;        // готовые полные строки

    LpAdj m_adj;
    using Item = std::pair<u32, u32>; // (длина списка, слот ключа)
    std::priority_queue<Item, std::vector<Item>, std::greater<Item>> m_heap;

    void push_lp(u32 slot, u32 len)
    {
        m_adj.set_in_heap(slot);
        m_heap.push({len, slot});
    }

    // Добавить строку: список её LP кладётся в общий пул.
    void append_row_lps(const std::vector<u64> &lps)
    {
        m_lps_off.push_back(static_cast<u32>(m_lps_pool.size()));
        m_lps_len.push_back(static_cast<u32>(lps.size()));
        m_lps_pool.insert(m_lps_pool.end(), lps.begin(), lps.end());
    }

    size_t row_lps_size(u32 id) const { return m_lps_len[id]; }
    const u64 *row_lps_ptr(u32 id) const { return m_lps_pool.data() + m_lps_off[id]; }

    std::vector<u64> m_lps_buf, m_merged_buf;
    size_t m_pruned_total = 0; // сколько листьев освобождено
    size_t m_input = 0;
    size_t m_merged = 0;
    size_t m_alive_hint = 0;

    // --- плоское хранение листьев -----------------------------------------

    static const u32 *at(const std::vector<u32> &v, u32 off)
    {
        return v.empty() ? nullptr : v.data() + off;
    }
    static const u16 *at(const std::vector<u16> &v, u32 off)
    {
        return v.empty() ? nullptr : v.data() + off;
    }
    static const std::pair<u32, u16> *at(const std::vector<std::pair<u32, u16>> &v, u32 off)
    {
        return v.empty() ? nullptr : v.data() + off;
    }
    static const std::pair<u64, u16> *at(const std::vector<std::pair<u64, u16>> &v, u32 off)
    {
        return v.empty() ? nullptr : v.data() + off;
    }
    static const std::pair<i64, u32> *at(const std::vector<std::pair<i64, u32>> &v, u32 off)
    {
        return v.empty() ? nullptr : v.data() + off;
    }

    u32 add_leaf(const Relation &r)
    {
        LeafEntry e{};
        e.flags = kLeafOccupied;
        if (r.rat_neg)
            e.flags |= 1;
        if (r.alg_neg)
            e.flags |= 2;

        e.off[0] = static_cast<u32>(m_idx_pool.size());
        e.len[0] = static_cast<u16>(r.rat_idx.size());
        m_idx_pool.insert(m_idx_pool.end(), r.rat_idx.begin(), r.rat_idx.end());
        m_pow_pool.insert(m_pow_pool.end(), r.rat_pow.begin(), r.rat_pow.end());

        e.off[1] = static_cast<u32>(m_idx_pool.size());
        e.len[1] = static_cast<u16>(r.alg_idx.size());
        m_idx_pool.insert(m_idx_pool.end(), r.alg_idx.begin(), r.alg_idx.end());
        m_pow_pool.insert(m_pow_pool.end(), r.alg_pow.begin(), r.alg_pow.end());

        e.off[2] = static_cast<u32>(m_lpr_pool.size());
        e.len[2] = static_cast<u16>(r.lp_rat.size());
        m_lpr_pool.insert(m_lpr_pool.end(), r.lp_rat.begin(), r.lp_rat.end());

        e.off[3] = static_cast<u32>(m_lpa_pool.size());
        e.len[3] = static_cast<u16>(r.lp_alg.size());
        m_lpa_pool.insert(m_lpa_pool.end(), r.lp_alg.begin(), r.lp_alg.end());

        e.off[4] = static_cast<u32>(m_ab_pool.size());
        e.len[4] = static_cast<u16>(r.ab.size());
        m_ab_pool.insert(m_ab_pool.end(), r.ab.begin(), r.ab.end());

        m_leaf.push_back(e);
        ++m_live_leaves;
        return static_cast<u32>(m_leaf.size() - 1);
    }

    // Занулить мёртвый лист. Память в пуле освободит compact().
    void free_leaf(u32 idx)
    {
        LeafEntry &e = m_leaf[idx];
        if (!(e.flags & kLeafOccupied))
            return;
        e.flags = 0;
        for (int k = 0; k < 5; ++k)
            e.len[k] = 0;
        --m_live_leaves;
    }

    RelationSpan leaf_span(u32 idx) const
    {
        const LeafEntry &e = m_leaf[idx];
        RelationSpan s;
        s.rat_idx = at(m_idx_pool, e.off[0]);
        s.rat_pow = at(m_pow_pool, e.off[0]);
        s.rat_n = e.len[0];
        s.alg_idx = at(m_idx_pool, e.off[1]);
        s.alg_pow = at(m_pow_pool, e.off[1]);
        s.alg_n = e.len[1];
        s.lp_rat = at(m_lpr_pool, e.off[2]);
        s.lp_rat_n = e.len[2];
        s.lp_alg = at(m_lpa_pool, e.off[3]);
        s.lp_alg_n = e.len[3];
        s.ab = at(m_ab_pool, e.off[4]);
        s.ab_n = e.len[4];
        s.rat_neg = (e.flags & 1u) != 0;
        s.alg_neg = (e.flags & 2u) != 0;
        return s;
    }

    // Уплотнить пулы: оставить только живые листья и перенумеровать их в
    // дереве склеек (листовой узел кодируется как -1-index).
    void compact()
    {
        std::vector<u32> remap(m_leaf.size(), kLeafDead);
        std::vector<LeafEntry> leaf;
        std::vector<u32> idx;
        std::vector<u16> pow;
        std::vector<std::pair<u32, u16>> lpr;
        std::vector<std::pair<u64, u16>> lpa;
        std::vector<std::pair<i64, u32>> ab;
        const size_t live = m_live_leaves;
        leaf.reserve(live);
        idx.reserve(live * 4);
        pow.reserve(live * 4);
        lpr.reserve(live * 2);
        lpa.reserve(live * 2);
        ab.reserve(live);

        for (u32 i = 0; i < m_leaf.size(); ++i) {
            const LeafEntry &e = m_leaf[i];
            if (!(e.flags & kLeafOccupied))
                continue;
            LeafEntry ne{};
            ne.flags = e.flags;

            ne.off[0] = static_cast<u32>(idx.size());
            ne.len[0] = e.len[0];
            idx.insert(idx.end(), m_idx_pool.begin() + e.off[0],
                       m_idx_pool.begin() + e.off[0] + e.len[0]);
            pow.insert(pow.end(), m_pow_pool.begin() + e.off[0],
                       m_pow_pool.begin() + e.off[0] + e.len[0]);

            ne.off[1] = static_cast<u32>(idx.size());
            ne.len[1] = e.len[1];
            idx.insert(idx.end(), m_idx_pool.begin() + e.off[1],
                       m_idx_pool.begin() + e.off[1] + e.len[1]);
            pow.insert(pow.end(), m_pow_pool.begin() + e.off[1],
                       m_pow_pool.begin() + e.off[1] + e.len[1]);

            ne.off[2] = static_cast<u32>(lpr.size());
            ne.len[2] = e.len[2];
            lpr.insert(lpr.end(), m_lpr_pool.begin() + e.off[2],
                       m_lpr_pool.begin() + e.off[2] + e.len[2]);

            ne.off[3] = static_cast<u32>(lpa.size());
            ne.len[3] = e.len[3];
            lpa.insert(lpa.end(), m_lpa_pool.begin() + e.off[3],
                       m_lpa_pool.begin() + e.off[3] + e.len[3]);

            ne.off[4] = static_cast<u32>(ab.size());
            ne.len[4] = e.len[4];
            ab.insert(ab.end(), m_ab_pool.begin() + e.off[4],
                      m_ab_pool.begin() + e.off[4] + e.len[4]);

            remap[i] = static_cast<u32>(leaf.size());
            leaf.push_back(ne);
        }

        auto remap_node = [&](i32 v) -> i32 {
            if (v >= 0)
                return v; // внутренний узел: номер не меняется
            const u32 l = static_cast<u32>(-1 - v);
            const u32 m = (l < remap.size()) ? remap[l] : kLeafDead;
            return (m == kLeafDead) ? kDeadNode : -1 - static_cast<i32>(m);
        };
        for (auto &nd : m_nodes) {
            nd.first = remap_node(nd.first);
            nd.second = remap_node(nd.second);
        }
        for (auto &nd : m_row_node)
            nd = remap_node(nd);

        m_idx_pool = std::move(idx);
        m_pow_pool = std::move(pow);
        m_lpr_pool = std::move(lpr);
        m_lpa_pool = std::move(lpa);
        m_ab_pool = std::move(ab);
        m_leaf = std::move(leaf);
        m_live_leaves = m_leaf.size();
    }

    // Развернуть дерево склеек в готовое соотношение и освободить его листья:
    // после материализации полной строки исходные соотношения больше не нужны,
    // а их данные занимают большую часть памяти фильтра.
    Relation materialize_release(i32 node)
    {
        std::vector<i32> stack;
        std::vector<u32> leaves;
        stack.push_back(node);
        while (!stack.empty()) {
            const i32 n = stack.back();
            stack.pop_back();
            if (n == kDeadNode)
                continue;
            if (n < 0) {
                leaves.push_back(static_cast<u32>(-1 - n));
            } else {
                const auto &nd = m_nodes[static_cast<size_t>(n)];
                stack.push_back(nd.first);
                stack.push_back(nd.second);
            }
        }
        if (leaves.empty())
            return Relation{};
        Relation out = relation_from_span(leaf_span(leaves[0]));
        for (size_t i = 1; i < leaves.size(); ++i)
            out = merge_relations(out, leaf_span(leaves[i]));
        for (u32 l : leaves)
            free_leaf(l);
        return out;
    }

    void work()
    {
        while (!m_heap.empty() && !stop_requested()) {
            const Item top = m_heap.top();
            m_heap.pop();
            const u32 slot = top.second;
            m_adj.clear_in_heap(slot);

            // Берём две живые строки с как можно меньшим числом LP: при
            // включённых 1LP/2LP склейка «гладкой» строки (один LP) с
            // многоперовой не даёт полной строки, хотя две гладкие дали бы
            // её сразу. Просматриваем ограниченное окно списка, чтобы не
            // терять амортизированную O(1) на длинных очередях.
            auto choose = [&](u32 s) -> std::optional<u32> {
                u32 tmp[16];
                int nt = 0;
                while (m_adj.len(s) > 0 && nt < 16) {
                    const u32 id = m_adj.front(s);
                    m_adj.pop_front(s);
                    if (!m_alive[id] || row_lps_size(id) > kMaxRowLps)
                        continue;
                    tmp[nt++] = id;
                }
                if (nt == 0)
                    return std::nullopt;
                int best = 0;
                for (int k = 1; k < nt; ++k)
                    if (row_lps_size(tmp[k]) < row_lps_size(tmp[best]))
                        best = k;
                const u32 chosen = tmp[best];
                for (int k = nt - 1; k >= 0; --k)
                    if (k != best)
                        m_adj.push_front(s, tmp[k]);
                return chosen;
            };
            const auto c1 = choose(slot);
            if (!c1)
                continue;
            const u32 r1 = *c1;
            const auto c2 = choose(slot);
            if (!c2) {
                m_adj.push_front(slot, r1);
                continue;
            }
            const u32 r2 = *c2;

            xor_lists(row_lps_ptr(r1), row_lps_size(r1), row_lps_ptr(r2), row_lps_size(r2),
                      m_merged_buf);
            const i32 node = static_cast<i32>(m_nodes.size());
            m_nodes.push_back({m_row_node[r1], m_row_node[r2]});
            m_alive[r1] = 0;
            m_alive[r2] = 0;
            ++m_merged;

            if (m_merged_buf.empty()) {
                m_full_rows.push_back(materialize_release(node));
                continue;
            }

            const u32 id = static_cast<u32>(m_lps_off.size());
            append_row_lps(m_merged_buf);
            m_row_node.push_back(node);
            m_alive.push_back(1);
            m_is_leaf.push_back(0); // строка из склейки: очищать её нельзя
            const u64 ww = static_cast<u64>(m_row_weight[r1])
                           + static_cast<u64>(m_row_weight[r2]);
            m_row_weight.push_back(
                static_cast<u32>(std::min<u64>(ww, std::numeric_limits<u32>::max())));
            for (u64 k : m_merged_buf) {
                u32 s = 0, n = 0;
                m_adj.push_back(k, id, s, n);
                if (n >= 2 && !m_adj.in_heap(s))
                    push_lp(s, n);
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
