#pragma once

// ---------------------------------------------------------------------------
// gnfs/la.hpp — линейная алгебра над GF(2) для GNFS.
//
// Строка матрицы — полное соотношение: столбцы это нечётные степени простых
// RFB/AFB, знаки сторон и квадратичные характеры. На выходе — наборы строк
// (индексов полных соотношений), XOR которых даёт нулевую строку: для такого
// набора произведение (a - b*m) — точный квадрат, а произведение (a - b*alpha)
// квадрат в Z[alpha] с точностью до единицы (её ловят квадратичные характеры).
//
// Реализация: разреженное исключение с историей строк. Опорные строки
// хранятся плотно (u64-вектор по столбцам + битовая история по строкам),
// поэтому объём ~ 2 * строки * столбцы / 8 байт. Перед исключением
// выкидываются синглетоны и делается SGE-сжатие строк малого веса.
// ---------------------------------------------------------------------------

#include "common.hpp"

#include <map>

namespace bignum::gnfs {

struct LaResult
{
    std::vector<std::vector<u32>> deps;   // зависимости: индексы строк
    size_t rows = 0;
    size_t cols = 0;
    size_t core_rows = 0;
    size_t core_cols = 0;
};

// ---------------------------------------------------------------------------
// Сжатие матрицы перед линейной алгеброй: синглетоны + SGE-слияние столбцов
// веса 2. Результат — те же строки/истории, но без строк, которые заведомо не
// могут дать зависимость. Используется и плотной СЛАУ (Gf2Solver), и блочным
// Ланцошем (см. driver.hpp): без сжатия Ланцош получает вдвое большую матрицу,
// а его зависимости — вдвое более плотные (медленный sqrt).
// ---------------------------------------------------------------------------
struct SgeStage
{
    std::vector<std::vector<u32>> cols;       // по строке: столбцы
    std::vector<std::vector<u32>> hist;       // по строке: исходные строки
    std::vector<char> live;                   // строка ещё в игре
    std::map<u32, std::vector<u32>> col_rows; // столбец -> строки
    size_t rows_in = 0;
    size_t after_singletons = 0;
    size_t merges = 0;
};

// Симметрическая разность двух отсортированных списков.
inline std::vector<u32> sge_sxor(const std::vector<u32> &a, const std::vector<u32> &b)
{
    std::vector<u32> out;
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
    return out;
}

// Максимальный средний вес живой строки, после которого SGE прекращают:
// дальше строки становятся слишком плотными, и блочный Ланцош начинает
// промахиваться кэшем сильнее, чем выигрывает от уменьшения матрицы.
// Переопределяется GNFS_SGE_MAX_AVG (0 отключает раннюю остановку).
inline double sge_max_avg_weight()
{
    static const double v = [] {
        if (const char *s = std::getenv("GNFS_SGE_MAX_AVG"))
            return std::strtod(s, nullptr);
        return 90.0;
    }();
    return v;
}

inline SgeStage sge_compress(std::vector<std::vector<u32>> rows, u32 ncols)
{
    SgeStage st;
    (void)ncols;
    size_t dbg_after_singletons = 0, dbg_merges = 0;
    const u32 R = static_cast<u32>(rows.size());
    std::vector<std::vector<u32>> cols(R);
    std::vector<std::vector<u32>> hist(R);
    std::vector<char> live(R, 0);
    std::map<u32, std::vector<u32>> col_rows;
    for (u32 r = 0; r < R; ++r) {
        cols[r] = std::move(rows[r]);
        if (cols[r].empty())
            continue;
        live[r] = 1;
        hist[r].push_back(r);
        for (u32 c : cols[r])
            col_rows[c].push_back(r);
    }
    rows.clear();
    rows.shrink_to_fit();

    size_t live_cnt = 0;
    size_t total_w = 0;
    for (u32 r = 0; r < R; ++r) {
        if (!live[r])
            continue;
        ++live_cnt;
        total_w += cols[r].size();
    }

    // Убирает ВСЕ вхождения строки r в столбец c (дубликаты возникают при
    // повторном переиндексировании слитой строки).
    auto drop_from_col = [&](u32 c, u32 r) {
        auto it = col_rows.find(c);
        if (it == col_rows.end())
            return;
        auto &v = it->second;
        v.erase(std::remove(v.begin(), v.end(), r), v.end());
        if (v.empty())
            col_rows.erase(it);
    };

    auto remove_row = [&](u32 r) {
        if (!live[r])
            return;
        total_w -= cols[r].size();
        --live_cnt;
        for (u32 c : cols[r])
            drop_from_col(c, r);
        live[r] = 0;
        cols[r].clear();
        hist[r].clear(); // иначе удалённая синглетоном строка попадёт в зависимости
    };

    // --- синглетоны ----------------------------------------------------
    auto prune_singletons = [&]() {
        std::vector<u32> stack;
        for (const auto &kv : col_rows)
            if (kv.second.size() == 1)
                stack.push_back(kv.first);
        while (!stack.empty()) {
            const u32 c = stack.back();
            stack.pop_back();
            auto it = col_rows.find(c);
            if (it == col_rows.end() || it->second.size() != 1)
                continue;
            const u32 r = it->second.front();
            std::vector<u32> aff = cols[r];
            remove_row(r);
            for (u32 ca : aff) {
                auto a = col_rows.find(ca);
                if (a != col_rows.end() && a->second.size() == 1)
                    stack.push_back(ca);
            }
        }
    };
    prune_singletons();
    dbg_after_singletons = 0;
    for (u32 r = 0; r < R; ++r)
        if (live[r])
            ++dbg_after_singletons;

    // --- SGE: строки малого веса ---------------------------------------
    // Столбец, встречающийся РОВНО в двух строках, позволяет их слить:
    // r1 <- r1+r2, r2 удаляется, столбец исчезает. Это биекция на
    // множестве зависимостей (любая зависимость содержит либо обе строки,
    // либо ни одной), поэтому пространство зависимостей сохраняется, а
    // заполнение падает.
    //
    // ВАЖНО: сливать 3 и более строк в ОДНУ нельзя — теряются зависимости,
    // использующие лишь часть из них. Для столбца веса k >= 2 правильная
    // операция — заменить k строк на k-1 разность (r_i XOR r_0) и удалить
    // r_0: пространство зависимостей сохраняется, а столбец исчезает.
    // Для веса 2 эта формула совпадает с прежним слиянием двух строк.
    const double max_avg = sge_max_avg_weight();
    for (size_t max_w : {2, 2, 2, 3, 4}) {
        if (max_avg > 0.0 && live_cnt > 0
            && static_cast<double>(total_w) / static_cast<double>(live_cnt) >= max_avg)
            break;
        std::vector<u32> cands;
        size_t scanned = 0;
        for (const auto &kv : col_rows) {
            if ((++scanned & 0xFFF) == 0 && stop_requested())
                break;
            if (kv.second.size() >= 2 && kv.second.size() <= max_w)
                cands.push_back(kv.first);
        }
        size_t processed = 0;
        for (u32 c : cands) {
            if (stop_requested())
                break;
            if (max_avg > 0.0 && ((++processed & 0x3FFu) == 0) && live_cnt > 0
                && static_cast<double>(total_w) / static_cast<double>(live_cnt) >= max_avg)
                break;
            auto it = col_rows.find(c);
            if (it == col_rows.end() || it->second.size() < 2
                || it->second.size() > max_w)
                continue;
            // Живые строки столбца. Отметки в col_rows могут содержать уже
            // удалённые строки (они вычищаются ниже через remove_row).
            std::vector<u32> rl;
            for (u32 r : it->second)
                if (live[r])
                    rl.push_back(r);
            if (rl.size() < 2)
                continue;
            std::sort(rl.begin(), rl.end(), [&](u32 a, u32 b) {
                return cols[a].size() < cols[b].size();
            });
            const u32 pivot = rl[0];
            if (cols[pivot].size() > 96)
                continue;
            if (rl.size() == 2) {
                const u32 r = rl[1];
                if (!live[r] || r == pivot)
                    continue;
                const std::vector<u32> old_cols = cols[pivot];
                total_w -= cols[pivot].size();
                cols[pivot] = sge_sxor(cols[pivot], cols[r]);
                total_w += cols[pivot].size();
                hist[pivot] = sge_sxor(hist[pivot], hist[r]);
                // Удаляем r полностью: иначе его id останется в col_rows и
                // «мёртвая» строка может быть выбрана опорой следующей
                // склейки — тогда история живой строки теряется.
                remove_row(r);
                ++dbg_merges;
                // Перестроить индекс для pivot: убрать по старым столбцам,
                // добавить по новым.
                for (u32 oc : old_cols)
                    drop_from_col(oc, pivot);
                for (u32 nc : cols[pivot])
                    col_rows[nc].push_back(pivot);
            } else {
                // k >= 3: r_i <- r_i XOR pivot для всех i > 0, затем pivot
                // удаляется как синглетон по столбцу c. Все истории меняются
                // так же, как строки, поэтому зависимости разворачиваются в
                // исходные строки без потерь.
                const std::vector<u32> base_cols = cols[pivot];
                const std::vector<u32> base_hist = hist[pivot];
                for (size_t k = 1; k < rl.size(); ++k) {
                    const u32 r = rl[k];
                    if (!live[r] || r == pivot)
                        continue;
                    const std::vector<u32> old_r_cols = cols[r];
                    const std::vector<u32> newc = sge_sxor(cols[r], base_cols);
                    const std::vector<u32> newh = sge_sxor(hist[r], base_hist);
                    total_w -= cols[r].size();
                    total_w += newc.size();
                    for (u32 oc : old_r_cols)
                        drop_from_col(oc, r);
                    cols[r] = newc;
                    hist[r] = newh;
                    for (u32 nc : cols[r])
                        col_rows[nc].push_back(r);
                    ++dbg_merges;
                }
                remove_row(pivot);
            }
        }
        prune_singletons();
    }

    st.cols = std::move(cols);
    st.hist = std::move(hist);
    st.live = std::move(live);
    st.col_rows = std::move(col_rows);
    st.rows_in = R;
    st.after_singletons = dbg_after_singletons;
    st.merges = dbg_merges;
    return st;
}

// Сжатое ядро (компактные номера строк): то, что получает блочный Ланцош.
struct SgeCore
{
    std::vector<std::vector<u32>> rows; // строки ядра (по столбцам)
    std::vector<std::vector<u32>> hist; // строка ядра -> исходные строки
    std::vector<u32> orig;              // строка ядра -> номер исходной строки
    size_t cols = 0;
};

inline SgeCore sge_core(SgeStage &&st)
{
    SgeCore core;
    // Живые столбцы перенумеровываем в компактные номера [0, core.cols):
    // Ланцош работает по числу столбцов, и «дырки» от выброшенных строк
    // ломают его проверку «строк больше, чем столбцов».
    std::map<u32, u32> remap;
    for (const auto &kv : st.col_rows)
        remap.emplace(kv.first, static_cast<u32>(remap.size()));
    core.cols = remap.size();
    for (const auto &kv : st.col_rows)
        for (u32 r : kv.second)
            core.orig.push_back(r);
    std::sort(core.orig.begin(), core.orig.end());
    core.orig.erase(std::unique(core.orig.begin(), core.orig.end()), core.orig.end());
    // Как и в плотной СЛАУ: сначала разреженные строки.
    std::sort(core.orig.begin(), core.orig.end(), [&](u32 a, u32 b) {
        return st.cols[a].size() < st.cols[b].size();
    });
    core.rows.reserve(core.orig.size());
    core.hist.reserve(core.orig.size());
    for (u32 r : core.orig) {
        std::vector<u32> row = std::move(st.cols[r]);
        for (u32 &c : row) {
            const auto it = remap.find(c);
            c = (it == remap.end()) ? 0 : it->second; // «мёртвых» столбцов быть не должно
        }
        core.rows.push_back(std::move(row));
        core.hist.push_back(std::move(st.hist[r]));
    }
    return core;
}

// Развернуть зависимость, найденную на сжатой матрице, в исходные строки.
inline std::vector<u32> sge_expand_dep(const SgeCore &core, const std::vector<u32> &dep)
{
    std::vector<u32> acc;
    for (u32 ci : dep) {
        if (ci >= core.hist.size())
            continue;
        acc = sge_sxor(acc, core.hist[ci]);
    }
    return acc;
}

class Gf2Solver
{
public:
    std::function<void(const std::string &)> status_cb;
    std::function<void(double, const std::string &)> progress_cb;

    // rows: для каждой строки — отсортированный список столбцов с единицей.
    LaResult solve(std::vector<std::vector<u32>> rows, u32 ncols_in, size_t max_deps)
    {
        LaResult res;
        res.rows = rows.size();
        res.cols = ncols_in;
        if (rows.size() <= 1)
            return res;

        SgeStage stage = sge_compress(std::move(rows), ncols_in);
        const u32 R = static_cast<u32>(stage.rows_in);
        const size_t dbg_after_singletons = stage.after_singletons;
        const size_t dbg_merges = stage.merges;
        auto &cols = stage.cols;
        auto &hist = stage.hist;
        auto &col_rows = stage.col_rows;

        if (status_cb)
            status_cb("GNFS: СЛАУ: после синглетонов " + std::to_string(dbg_after_singletons)
                      + ", склеек " + std::to_string(dbg_merges) + ", живых столбцов "
                      + std::to_string(col_rows.size()));
        // --- сборка активного ядра -----------------------------------------
        std::vector<u32> core;
        for (const auto &kv : col_rows)
            for (u32 r : kv.second)
                core.push_back(r);
        std::sort(core.begin(), core.end());
        core.erase(std::unique(core.begin(), core.end()), core.end());
        res.core_rows = core.size();
        res.core_cols = col_rows.size();
        size_t dead = 0;
        for (u32 r : core)
            if (cols[r].empty())
                ++dead;
        if (status_cb)
            status_cb("GNFS: СЛАУ: ядро " + std::to_string(core.size()) + " строк x "
                      + std::to_string(col_rows.size()) + " столбцов (вход "
                      + std::to_string(R) + " x " + std::to_string(ncols_in) + ", мертвых "
                      + std::to_string(dead) + ")");
        if (core.empty() || core.size() <= col_rows.size())
            return res;

        std::sort(core.begin(), core.end(), [&](u32 a, u32 b) {
            return cols[a].size() < cols[b].size();
        });

        // --- строки, ставшие пустыми (готовые зависимости) -------------------
        for (u32 r = 0; r < R && res.deps.size() < max_deps; ++r) {
            if (cols[r].empty() && !hist[r].empty()) {
                res.deps.push_back(std::move(hist[r]));
                hist[r].clear();
            }
        }

        const size_t vec_words = (static_cast<size_t>(ncols_in) + 63) / 64;

        // Опоры хранятся в плоских массивах по номеру столбца: в горячем цикле
        // это дешевле хеш-таблицы (нет промахов по хешу на каждый шаг) и даёт
        // предсказуемое обращение к памяти. Пустой вектор = опоры нет.
        //
        // Вместо плотной «истории» (битовый вектор на каждую опору, столько же
        // байт, сколько у самой строки) храним запись исключений `used` —
        // номера столбцов-опор, которые прибавлялись к строке. Зависимость
        // восстанавливается обратным ходом после исключения: это вдвое меньше
        // памяти и вдвое меньше байт на шаг.
        struct Pivot
        {
            std::vector<u64> vec;
            std::vector<u32> used;
            u32 row = 0;
        };
        std::vector<Pivot> pivots(ncols_in);
        std::vector<u32> pivot_order;
        pivot_order.reserve(core.size());

        struct ZeroRow
        {
            u32 row;
            std::vector<u32> used;
        };
        std::vector<ZeroRow> zero_list;

        size_t zero_rows = 0, zero_empty_hist = 0;
        std::vector<u64> vec;   // переиспользуемый буфер текущей строки
        std::vector<u32> used;  // запись исключений текущей строки
        const auto t0 = std::chrono::steady_clock::now();
        for (size_t ord = 0; ord < core.size(); ++ord) {
            if ((ord & 0x7) == 0 && stop_requested())
                break;
            if (progress_cb && (ord & 0x3FF) == 0 && !core.empty())
                progress_cb(static_cast<double>(ord) / static_cast<double>(core.size()),
                            "исключение Гаусса");
            if (status_cb && (ord & 0x3FFF) == 0 && ord > 0) {
                const double secs =
                    std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                status_cb("GNFS: СЛАУ: " + std::to_string(ord) + " / "
                          + std::to_string(core.size()) + " строк, "
                          + std::to_string(static_cast<u64>(ord / std::max(0.001, secs)))
                          + " строк/с, опор " + std::to_string(pivot_order.size()));
            }
            const u32 r = core[ord];
            vec.assign(vec_words, 0);
            for (u32 c : cols[r])
                vec[c >> 6] ^= (1ULL << (c & 63));
            used.clear();

            int msb = highest_bit(vec);
            while (msb >= 0) {
                Pivot &pv = pivots[static_cast<size_t>(msb)];
                if (pv.vec.empty()) {
                    pv.vec = std::move(vec);
                    pv.used = std::move(used);
                    pv.vec.shrink_to_fit();
                    pv.used.shrink_to_fit();
                    pv.row = r;
                    pivot_order.push_back(static_cast<u32>(msb));
                    break;
                }
                const size_t top_w = static_cast<size_t>(msb) >> 6;
                const u64 *src = pv.vec.data();
                u64 *dst = vec.data();
                for (size_t w = 0; w <= top_w; ++w)
                    dst[w] ^= src[w];
                used.push_back(static_cast<u32>(msb));
                msb = highest_bit(vec);
            }
            if (msb >= 0)
                continue;

            // нулевая строка -> потенциальная зависимость
            ++zero_rows;
            if (used.empty())
                ++zero_empty_hist;
            else
                zero_list.push_back(ZeroRow{r, used});
            if (zero_list.size() >= max_deps)
                break;
        }

        // Восстановление зависимостей обратным ходом. Опоры создавались в
        // порядке pivot_order, и каждая опора прибавляет только более ранние,
        // поэтому достаточно пройти порядок в обратную сторону, распространяя
        // чётность.
        if (!zero_list.empty()) {
            std::vector<unsigned char> par(ncols_in, 0);
            std::vector<u32> touched;
            std::vector<u32> comb, part;
            for (const ZeroRow &zr : zero_list) {
                touched.clear();
                for (u32 c : zr.used) {
                    if (!par[c])
                        touched.push_back(c);
                    par[c] ^= 1;
                }
                for (size_t i = pivot_order.size(); i-- > 0;) {
                    const u32 c = pivot_order[i];
                    if (!par[c])
                        continue;
                    for (u32 q : pivots[c].used) {
                        if (!par[q])
                            touched.push_back(q);
                        par[q] ^= 1;
                    }
                }
                // Набор участвующих строк ядра, затем разворот через hist:
                // после синглетонов и склеек строка ядра — это XOR нескольких
                // исходных строк, и зависимость нужна именно в исходных.
                part.clear();
                part.push_back(zr.row);
                for (u32 c : touched)
                    if (par[c])
                        part.push_back(pivots[c].row);
                std::sort(part.begin(), part.end());
                part.erase(std::unique(part.begin(), part.end()), part.end());
                comb.clear();
                for (u32 rr : part)
                    comb.insert(comb.end(), hist[rr].begin(), hist[rr].end());
                std::sort(comb.begin(), comb.end());
                // XOR исходных строк: оставляем нечётные вхождения.
                {
                    size_t w = 0;
                    for (size_t i = 0; i < comb.size();) {
                        size_t j = i;
                        while (j < comb.size() && comb[j] == comb[i])
                            ++j;
                        if ((j - i) & 1)
                            comb[w++] = comb[i];
                        i = j;
                    }
                    comb.resize(w);
                }
                for (u32 c : touched)
                    par[c] = 0;
                if (comb.size() > 1)
                    res.deps.push_back(comb);
            }
        }
        if (status_cb)
            status_cb("GNFS: СЛАУ: нулевых строк " + std::to_string(zero_rows)
                      + " (из них с пустой историей " + std::to_string(zero_empty_hist)
                      + "), опор " + std::to_string(pivot_order.size()));
        return res;
    }

private:
    static int highest_bit(const std::vector<u64> &v)
    {
        for (int w = static_cast<int>(v.size()) - 1; w >= 0; --w) {
            if (v[static_cast<size_t>(w)] != 0)
                return w * 64 + (63 - std::countl_zero(v[static_cast<size_t>(w)]));
        }
        return -1;
    }
};

} // namespace bignum::gnfs
