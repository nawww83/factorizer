#pragma once

// ---------------------------------------------------------------------------
// siqs/la.hpp — линейная алгебра GF(2) для SIQS.
//
// Матрица строится из полных соотношений: столбцы — нечётные степени простых
// факторной базы, отдельный столбец — знак соотношения. Решение гибридное:
// на больших матрицах сначала пробуется параллельный блочный Ланцош из
// gnfs/lanczos.hpp, при неудаче или на малых размерах — плотный решатель
// gnfs/la.hpp (синглетоны + SGE + исключение с обратным восстановлением).
// ---------------------------------------------------------------------------

#include "common.hpp"
#include "relation.hpp"

#include "../gnfs/la.hpp"
#include "../gnfs/lanczos.hpp"

#include <cstdlib>

namespace bignum::siqs_xor {

// Порог включения блочного Ланцоша по числу столбцов матрицы. На малых
// размерах плотный Гаусс занимает доли секунды, и накладные расходы Ланцоша
// не окупаются. SIQS_LANCZOS=1 / SIQS_NO_LANCZOS=1 форсируют выбор,
// SIQS_LANCZOS_MIN_COLS переопределяет порог для замеров.
inline u32 siqs_lanczos_min_cols()
{
    const char *env = std::getenv("SIQS_LANCZOS_MIN_COLS");
    if (env && *env)
    {
        char *end = nullptr;
        const unsigned long value = std::strtoul(env, &end, 10);
        if (end != env)
            return static_cast<u32>(value);
    }
    return 4096U;
}

inline std::string siqs_relabel_la_status(const std::string &s)
{
    static const std::string from = "GNFS: СЛАУ:";
    if (s.compare(0, from.size(), from) == 0)
        return "SIQS: СЛАУ:" + s.substr(from.size());
    return s;
}

inline std::string siqs_seconds_str(double secs)
{
    char buf[32];
    std::snprintf(buf, sizeof(buf), "%.2f", secs);
    return buf;
}

struct SiqsLaMatrix
{
    std::vector<std::vector<u32>> rows; // отсортированные списки столбцов
    std::vector<u32> row_to_relation;   // строка матрицы -> индекс соотношения
    std::vector<std::vector<u32>> direct_deps; // пустые строки — сразу зависимости
};

inline SiqsLaMatrix build_siqs_gf2_matrix(const std::vector<FullRelation> &relations,
                                          u32 num_primes)
{
    SiqsLaMatrix out;
    const u32 sign_col = num_primes;
    out.rows.reserve(relations.size());
    out.row_to_relation.reserve(relations.size());

    for (u32 r = 0; r < static_cast<u32>(relations.size()); ++r)
    {
        const FullRelation &rel = relations[r];
        std::vector<u32> cols;
        cols.reserve(rel.exps.size() + 1);
        for (const auto &fe : rel.exps)
            if (fe.cnt & 1)
                cols.push_back(fe.idx);
        if (rel.sign == -1)
            cols.push_back(sign_col);

        // После ситеза exps обычно уже уникальны, но склейка строк может
        // дать повторы: важна только чётность вхождения каждого столбца.
        std::sort(cols.begin(), cols.end());
        size_t w = 0;
        for (size_t i = 0; i < cols.size();)
        {
            size_t j = i + 1;
            while (j < cols.size() && cols[j] == cols[i])
                ++j;
            if ((j - i) & 1U)
                cols[w++] = cols[i];
            i = j;
        }
        cols.resize(w);

        if (cols.empty())
        {
            out.direct_deps.push_back({r});
            continue;
        }
        out.rows.push_back(std::move(cols));
        out.row_to_relation.push_back(r);
    }
    return out;
}

inline std::vector<std::vector<u32>> translate_siqs_deps(
    const std::vector<std::vector<u32>> &src, const std::vector<u32> &row_to_relation)
{
    std::vector<std::vector<u32>> out;
    out.reserve(src.size());
    for (const auto &dep : src)
    {
        std::vector<u32> tr;
        tr.reserve(dep.size());
        for (u32 idx : dep)
            if (idx < row_to_relation.size())
                tr.push_back(row_to_relation[idx]);
        std::sort(tr.begin(), tr.end());
        tr.erase(std::unique(tr.begin(), tr.end()), tr.end());
        if (!tr.empty())
            out.push_back(std::move(tr));
    }
    return out;
}

inline void append_siqs_deps(std::vector<std::vector<u32>> &dst,
                             std::vector<std::vector<u32>> &&add, size_t max_deps)
{
    for (auto &dep : add)
    {
        if (dst.size() >= max_deps)
            break;
        bool dup = false;
        for (const auto &existing : dst)
            if (existing == dep)
            {
                dup = true;
                break;
            }
        if (!dup)
            dst.push_back(std::move(dep));
    }
}

inline std::vector<std::vector<u32>> solve_siqs_linear_system(
    const std::vector<FullRelation> &relations, u32 num_primes, unsigned threads,
    const std::function<void(const std::string &)> &status_cb,
    const std::function<void(double, const std::string &)> &progress_cb)
{
    constexpr size_t kMaxDeps = 16;
    SiqsLaMatrix mat = build_siqs_gf2_matrix(relations, num_primes);
    std::vector<std::vector<u32>> deps = std::move(mat.direct_deps);
    if (mat.rows.size() < 2 || deps.size() >= kMaxDeps)
        return deps;

    const u32 ncols = num_primes + 1;
    const bool no_lanczos = std::getenv("SIQS_NO_LANCZOS") != nullptr;
    const bool force_lanczos = std::getenv("SIQS_LANCZOS") != nullptr;
    const bool want_lanczos =
        !no_lanczos && (force_lanczos || ncols >= siqs_lanczos_min_cols());

    if (want_lanczos && mat.rows.size() > ncols)
    {
        const auto t0 = std::chrono::steady_clock::now();
        const u32 nthreads = std::max(1U, threads);
        auto lr = bignum::gnfs::block_lanczos(mat.rows, ncols, kMaxDeps, nthreads,
                                              status_cb);
        const double secs =
            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (lr && !lr->deps.empty())
        {
            auto translated =
                translate_siqs_deps(lr->deps, mat.row_to_relation);
            append_siqs_deps(deps, std::move(translated), kMaxDeps);
            if (status_cb)
                status_cb("SIQS: Ланцош: зависимостей "
                          + std::to_string(deps.size()) + " за "
                          + siqs_seconds_str(secs) + " с (итераций "
                          + std::to_string(lr->iterations) + ", потоков "
                          + std::to_string(nthreads) + ")");
            if (!deps.empty())
                return deps;
        }
        if (stop_requested())
            return deps;
        if (status_cb)
            status_cb("SIQS: Ланцош не дал зависимостей за "
                      + siqs_seconds_str(secs)
                      + " с, переходим к плотному решателю");
    }

    bignum::gnfs::Gf2Solver solver;
    solver.status_cb = [&](const std::string &s)
    {
        if (status_cb)
            status_cb(siqs_relabel_la_status(s));
    };
    if (progress_cb)
        solver.progress_cb = [&](double f, const std::string &t)
        {
            progress_cb(0.86 + 0.12 * f, t);
        };
    auto res = solver.solve(std::move(mat.rows), ncols, kMaxDeps);
    auto translated = translate_siqs_deps(res.deps, mat.row_to_relation);
    append_siqs_deps(deps, std::move(translated), kMaxDeps);
    return deps;
}

} // namespace bignum::siqs_xor
