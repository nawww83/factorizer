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

class Gf2Solver
{
public:
    std::function<void(const std::string &)> status_cb;

    // rows: для каждой строки — отсортированный список столбцов с единицей.
    LaResult solve(std::vector<std::vector<u32>> rows, u32 ncols_in, size_t max_deps)
    {
        LaResult res;
        res.rows = rows.size();
        res.cols = ncols_in;
        if (rows.size() <= 1)
            return res;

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

        auto drop_from_col = [&](u32 c, u32 r) {
            auto it = col_rows.find(c);
            if (it == col_rows.end())
                return;
            auto &v = it->second;
            auto p = std::find(v.begin(), v.end(), r);
            if (p != v.end())
                v.erase(p);
            if (v.empty())
                col_rows.erase(it);
        };

        auto remove_row = [&](u32 r) {
            if (!live[r])
                return;
            for (u32 c : cols[r])
                drop_from_col(c, r);
            live[r] = 0;
            cols[r].clear();
            hist[r].clear(); // иначе удалённая синглетоном строка попадёт в зависимости
        };

        // Симметрическая разность двух отсортированных списков.
        static auto sxor = [](const std::vector<u32> &a, const std::vector<u32> &b) {
            std::vector<u32> out;
            out.reserve(a.size() + b.size());
            size_t i = 0, j = 0;
            while (i < a.size() && j < b.size()) {
                if (a[i] < b[j])
                    out.push_back(a[i++]);
                else if (b[j] < a[i])
                    out.push_back(b[j++]);
                else {
                    ++i;
                    ++j;
                }
            }
            while (i < a.size())
                out.push_back(a[i++]);
            while (j < b.size())
                out.push_back(b[j++]);
            return out;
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

        // --- SGE: строки малого веса ---------------------------------------
        // Столбец, встречающийся в 2..4 строках, «сливает» их: строки
        // складываются, столбец исчезает. Это резко уменьшает заполнение на
        // матрицах с 2LP-структурой.
        for (size_t max_w : {2, 2, 3, 3, 4}) {
            std::vector<u32> cands;
            for (const auto &kv : col_rows)
                if (kv.second.size() >= 2 && kv.second.size() <= max_w)
                    cands.push_back(kv.first);
            for (u32 c : cands) {
                if (stop_requested())
                    break;
                auto it = col_rows.find(c);
                if (it == col_rows.end() || it->second.size() < 2
                    || it->second.size() > max_w)
                    continue;
                std::vector<u32> rl = it->second;
                std::sort(rl.begin(), rl.end(), [&](u32 a, u32 b) {
                    return cols[a].size() < cols[b].size();
                });
                const u32 pivot = rl[0];
                if (cols[pivot].size() > 64)
                    continue;
                std::vector<u32> old_cols = cols[pivot];
                std::vector<u32> old_hist = hist[pivot];
                for (size_t k = 1; k < rl.size(); ++k) {
                    const u32 r = rl[k];
                    if (!live[r] || r == pivot)
                        continue;
                    cols[pivot] = sxor(cols[pivot], cols[r]);
                    hist[pivot] = sxor(hist[pivot], hist[r]);
                    live[r] = 0;
                    cols[r].clear();
                    hist[r].clear();
                }
                // Перестроить индекс для pivot: убрать по старым столбцам,
                // добавить по новым.
                for (u32 oc : old_cols)
                    drop_from_col(oc, pivot);
                for (u32 nc : cols[pivot])
                    col_rows[nc].push_back(pivot);
                (void)old_hist;
            }
            prune_singletons();
        }

        // --- сборка активного ядра -----------------------------------------
        std::vector<u32> core;
        for (const auto &kv : col_rows)
            for (u32 r : kv.second)
                core.push_back(r);
        std::sort(core.begin(), core.end());
        core.erase(std::unique(core.begin(), core.end()), core.end());
        res.core_rows = core.size();
        res.core_cols = col_rows.size();
        if (status_cb)
            status_cb("GNFS: СЛАУ: ядро " + std::to_string(core.size()) + " строк x "
                      + std::to_string(col_rows.size()) + " столбцов (вход "
                      + std::to_string(R) + " x " + std::to_string(ncols_in) + ")");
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
        const size_t hist_words = (core.size() + 63) / 64;

        struct Pivot
        {
            std::vector<u64> vec;
            std::vector<u64> hist;
        };
        std::unordered_map<u32, Pivot> pivots;
        pivots.reserve(core.size() * 2);

        const auto t0 = std::chrono::steady_clock::now();
        for (size_t ord = 0; ord < core.size(); ++ord) {
            if ((ord & 0xFF) == 0 && stop_requested())
                break;
            if (status_cb && (ord & 0x3FFF) == 0 && ord > 0) {
                const double secs =
                    std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                status_cb("GNFS: СЛАУ: " + std::to_string(ord) + " / "
                          + std::to_string(core.size()) + " строк, "
                          + std::to_string(static_cast<u64>(ord / std::max(0.001, secs)))
                          + " строк/с, опор " + std::to_string(pivots.size()));
            }
            const u32 r = core[ord];
            std::vector<u64> vec(vec_words, 0);
            for (u32 c : cols[r])
                vec[c >> 6] ^= (1ULL << (c & 63));
            std::vector<u64> hvec(hist_words, 0);
            hvec[ord >> 6] |= (1ULL << (ord & 63));

            int msb = highest_bit(vec);
            while (msb >= 0) {
                auto it = pivots.find(static_cast<u32>(msb));
                if (it == pivots.end()) {
                    pivots.emplace(static_cast<u32>(msb),
                                   Pivot{std::move(vec), std::move(hvec)});
                    break;
                }
                const size_t top_w = static_cast<size_t>(msb) >> 6;
                const auto &pv = it->second.vec;
                for (size_t w = 0; w <= top_w; ++w)
                    vec[w] ^= pv[w];
                const auto &ph = it->second.hist;
                for (size_t w = 0; w < hist_words; ++w)
                    hvec[w] ^= ph[w];
                msb = highest_bit(vec);
            }
            if (msb >= 0)
                continue;

            // нулевая строка -> зависимость
            std::vector<u32> comb;
            for (size_t w = 0; w < hist_words; ++w) {
                u64 word = hvec[w];
                while (word) {
                    const int b = static_cast<int>(std::countr_zero(word));
                    const size_t idx = w * 64 + static_cast<size_t>(b);
                    comb = sxor(comb, hist[core[idx]]);
                    word &= (word - 1);
                }
            }
            if (!comb.empty()) {
                res.deps.push_back(std::move(comb));
                if (res.deps.size() >= max_deps)
                    break;
            }
        }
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
