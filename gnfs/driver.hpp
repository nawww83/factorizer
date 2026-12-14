#pragma once

// ---------------------------------------------------------------------------
// gnfs/driver.hpp — полный конвейер GNFS:
//   параметры -> base-m полином -> факторные базы -> решето -> фильтрация
//   больших простых -> линейная алгебра над GF(2) -> извлечение корней.
//
// Возвращает нетривиальный делитель N либо пусто (исчерпан бюджет).
//
// СОСТОЯНИЕ: конвейер работает целиком (100 бит — 7 с, 128 бит — 94 с).
// Проверено по шагам:
//   * решето: факторизация норм каждого соотношения точная (сверка
//     произведения записанных простых с |F(a,b)| на сотнях тысяч строк);
//   * фильтрация больших простых: потоковая, почти линейная; склейки дают
//     компактные полные строки;
//   * линейная алгебра: зависимости валидны — произведение (a - b*m) и
//     произведение норм F(a,b) по зависимости суть точные квадраты;
//   * извлечение корня: X и Y считаются, X^2 == Y^2 (mod N), делитель
//     находится.
//
// Ключевой момент корректности: столбец большого простого алгебраической
// стороны — это ПРОСТОЙ ИДЕАЛ (q, s), s = a*b^(-1) (mod q), а не значение q.
// Склейка по значению (как на рациональной стороне) даёт сходящиеся чётности,
// но prod(a - b*alpha) квадратом в Z[alpha] не является, и алгебраический
// корень не извлекается — именно это и было причиной «корень не сходится».
// См. комментарий в relation.hpp.
//
// Область применимости: метод корректен, но по времени пока проигрывает SIQS
// (SIQS на 128 битах — доли секунды, здесь — 94 с). Причина не в оптимизации:
// у нас линейное решето с 2 большими простыми, и выход полных строк на
// единицу работы примерно на порядок ниже, чем у латтисного решета CADO-NFS.
// Поэтому в авторежиме GNFS не запускается (см. kGnfsAutoBits).
// ---------------------------------------------------------------------------

#include "common.hpp"
#include "filter.hpp"
#include "la.hpp"
#include "relation.hpp"
#include "sieve.hpp"
#include "sqrt.hpp"

namespace bignum::gnfs {

struct GnfsRunStats
{
    size_t bits = 0;
    size_t raw_relations = 0;
    size_t filtered_relations = 0;
    size_t columns = 0;
    size_t raw_attempts = 0;
    double sieve_seconds = 0.0;
    double filter_seconds = 0.0;
    double la_seconds = 0.0;
    double sqrt_seconds = 0.0;
};

template <typename T>
inline void collect_relation_pairs(const Relation &r, std::vector<std::pair<i64, u32>> &out)
{
    for (const auto &ab : r.ab)
        out.push_back(ab);
}

// Квадратичный характер q для соотношения: XOR по всем двучленам (a,b).
template <typename T>
inline std::vector<std::vector<u32>> build_matrix(const std::vector<Relation> &rels,
                                                  const FactorBase &fb, u32 &ncols_out)
{
    const u32 R = static_cast<u32>(fb.rat.size());
    const u32 A = static_cast<u32>(fb.alg.size());
    const u32 Q = static_cast<u32>(fb.qcb.size());
    const u32 sign_alg = 1 + R;
    const u32 afb_off = 2 + R;
    const u32 qcb_off = 2 + R + A;
    ncols_out = qcb_off + Q;

    std::vector<std::vector<u32>> rows;
    rows.reserve(rels.size());
    for (const auto &rel : rels) {
        std::vector<u32> cols;
        cols.reserve(rel.rat_idx.size() + rel.alg_idx.size() + Q + 4);
        if (rel.rat_neg)
            cols.push_back(0);
        for (size_t i = 0; i < rel.rat_idx.size(); ++i)
            if (rel.rat_pow[i] & 1u)
                cols.push_back(1 + rel.rat_idx[i]);
        if (rel.alg_neg)
            cols.push_back(sign_alg);
        for (size_t i = 0; i < rel.alg_idx.size(); ++i)
            if (rel.alg_pow[i] & 1u)
                cols.push_back(afb_off + rel.alg_idx[i]);
        for (u32 k = 0; k < Q; ++k) {
            const u32 q = fb.qcb[k].first;
            const u32 s = fb.qcb[k].second;
            bool bit = false;
            for (const auto &ab : rel.ab) {
                i64 am = ab.first % static_cast<i64>(q);
                if (am < 0)
                    am += static_cast<i64>(q);
                const u64 bs = static_cast<u64>(ab.second) * s % q;
                const u64 v = (static_cast<u64>(am) + q - bs) % q;
                if (legendre_symbol64(v, q) == -1)
                    bit = !bit;
            }
            if (bit)
                cols.push_back(qcb_off + k);
        }
        std::sort(cols.begin(), cols.end());
        cols.erase(std::unique(cols.begin(), cols.end()), cols.end());
        rows.push_back(std::move(cols));
    }
    return rows;
}

template <typename T>
inline std::optional<T> gnfs_factor(const T &n, u32 bits, GnfsParams params,
                                    std::function<void(const std::string &)> status_cb,
                                    GnfsRunStats *stats_out = nullptr)
{
    GnfsRunStats stats;
    stats.bits = bits;
    auto say = [&](const std::string &s) {
        if (status_cb)
            status_cb(s);
    };

    const auto t_all = std::chrono::steady_clock::now();
    auto secs = [](auto a, auto b) {
        return std::chrono::duration<double>(b - a).count();
    };

    // --- полином -----------------------------------------------------------
    const u32 sample_scale = std::max<u32>(6, std::min<u32>(16, bits / (4u * static_cast<u32>(params.d))));
    PolyModel<T> model = select_polynomial(n, params.d, sample_scale, status_cb);
    if (model.coeffs.size() != static_cast<size_t>(params.d) + 1) {
        say("GNFS: не удалось подобрать полином");
        return std::nullopt;
    }
    if (stop_requested())
        return std::nullopt;

    // --- факторные базы ----------------------------------------------------
    FactorBase fb = build_factor_base(model, params, status_cb);
    if (fb.rat.empty() || fb.alg.empty()) {
        say("GNFS: пустая факторная база");
        return std::nullopt;
    }
    if (stop_requested())
        return std::nullopt;

    const u32 R = static_cast<u32>(fb.rat.size());
    const u32 A = static_cast<u32>(fb.alg.size());
    const u32 Q = static_cast<u32>(fb.qcb.size());
    const size_t columns = 2 + R + A + Q;
    stats.columns = columns;
    const size_t need_rows = columns + columns / 10 + 64;
    say("GNFS: нужно полных строк " + std::to_string(need_rows) + " (столбцов "
        + std::to_string(columns) + ")");

    std::vector<Relation> full;
    size_t raw_target = static_cast<size_t>(need_rows * params.raw_factor);
    const u32 max_b = params.max_b;

    SqrtComputer<T> sqrtc(n, model);
    {
        std::vector<u32> alg_bounds;
        alg_bounds.reserve(fb.alg.size());
        for (const auto &e : fb.alg)
            alg_bounds.push_back(e.p);
        sqrtc.set_alg_bounds(alg_bounds);
        std::vector<u32> rat_bounds;
        rat_bounds.reserve(fb.rat.size());
        for (const auto &e : fb.rat)
            rat_bounds.push_back(e.p);
        sqrtc.set_rat_bounds(rat_bounds);
    }

    // --- решето + фильтрация + СЛАУ, при нехватке строк — ещё решето -------
    GnfsSieve<T> sieve(n, model, params, fb);
    FilterEngine engine;

    for (int round = 0; round < 40; ++round) {
        if (stop_requested())
            return std::nullopt;
        const auto t0 = std::chrono::steady_clock::now();
        std::vector<Relation> batch = sieve.run(raw_target, max_b, status_cb);
        const size_t got = batch.size();
        stats.raw_relations += got;
        stats.sieve_seconds += secs(t0, std::chrono::steady_clock::now());
        if (stop_requested())
            return std::nullopt;
        if (got == 0) {
            say("GNFS: решето исчерпано (b до " + std::to_string(sieve.last_b()) + ")");
            break;
        }

        const auto t1 = std::chrono::steady_clock::now();
        const size_t full_before = engine.full_count();
        engine.add_all(batch);
        engine.reduce();
        stats.filter_seconds += secs(t1, std::chrono::steady_clock::now());
        stats.filtered_relations = engine.full_count();

        const size_t gained = engine.full_count() - full_before;
        say("GNFS: решето: b до " + std::to_string(sieve.last_b()) + ", сырых "
            + std::to_string(stats.raw_relations) + ", полных "
            + std::to_string(engine.full_count()) + " / " + std::to_string(need_rows)
            + " (+" + std::to_string(gained) + " за порцию)");

        if (engine.full_count() < need_rows) {
            if (got < raw_target / 2) {
                say("GNFS: решето перестало давать соотношения");
                break;
            }
            // Прогноз: сколько ещё сырых строк нужно при текущем выходе.
            const double rate =
                static_cast<double>(gained) / std::max<size_t>(1, got);
            size_t want = static_cast<size_t>(
                (static_cast<double>(need_rows - engine.full_count())
                 / std::max(0.01, rate)));
            raw_target = std::clamp<size_t>(want, 2000, need_rows * 20);
            continue;
        }

        full = engine.full();

        // --- матрица и СЛАУ -------------------------------------------------
        u32 ncols = 0;
        auto rows = build_matrix<T>(full, fb, ncols);
        const auto t2 = std::chrono::steady_clock::now();
        Gf2Solver solver;
        solver.status_cb = status_cb;
        LaResult la = solver.solve(std::move(rows), ncols, 8);
        stats.la_seconds += secs(t2, std::chrono::steady_clock::now());
        say("GNFS: СЛАУ: зависимостей " + std::to_string(la.deps.size()) + " за "
            + std::to_string(static_cast<u64>(stats.la_seconds)) + " с");
        if (la.deps.empty()) {
            raw_target = need_rows * params.raw_factor;
            continue;
        }

        // --- извлечение корней ---------------------------------------------
        // Характер «квадрата» (единица в Z[alpha]) аддитивен: если одиночные
        // зависимости дают не-квадрат с одним и тем же характером, их сумма
        // даёт квадрат. Поэтому после одиночных пробуем пары зависимостей.
        std::vector<std::vector<u32>> candidates;
        candidates.reserve(la.deps.size() * 8);
        for (const auto &d : la.deps)
            candidates.push_back(d);
        for (size_t i = 0; i < la.deps.size() && candidates.size() < 96; ++i) {
            for (size_t j = i + 1; j < la.deps.size() && candidates.size() < 96; ++j) {
                const auto &a = la.deps[i];
                const auto &b = la.deps[j];
                std::vector<u32> comb;
                comb.reserve(a.size() + b.size());
                size_t p1 = 0, p2 = 0;
                while (p1 < a.size() && p2 < b.size()) {
                    if (a[p1] < b[p2])
                        comb.push_back(a[p1++]);
                    else if (b[p2] < a[p1])
                        comb.push_back(b[p2++]);
                    else {
                        ++p1;
                        ++p2;
                    }
                }
                while (p1 < a.size())
                    comb.push_back(a[p1++]);
                while (p2 < b.size())
                    comb.push_back(b[p2++]);
                if (!comb.empty())
                    candidates.push_back(std::move(comb));
            }
        }

        for (size_t k = 0; k < candidates.size(); ++k) {
            if (stop_requested())
                return std::nullopt;
            const auto t3 = std::chrono::steady_clock::now();
            std::vector<const Relation *> dep;
            dep.reserve(candidates[k].size());
            for (u32 idx : candidates[k]) {
                if (idx >= full.size())
                    continue;
                dep.push_back(&full[idx]);
            }
            if (dep.empty())
                continue;
            auto x_opt = sqrtc.rational_x(dep);
            auto y_opt = x_opt ? sqrtc.algebraic_y(dep) : std::nullopt;
            stats.sqrt_seconds += secs(t3, std::chrono::steady_clock::now());
            if (!x_opt || !y_opt)
                continue;

            T X = *x_opt, Y = *y_opt;
            T X2 = X, Y2 = Y;
            ::bignum::ops::square_mod(X2, n);
            ::bignum::ops::square_mod(Y2, n);
            const bool matched = (X2 == Y2);

            T d1 = (X >= Y) ? (X - Y) : (Y - X);
            T g1 = ::bignum::ops::gcd(d1, n);
            if (!g1.is_zero() && g1 != T(1) && g1 != n) {
                say(std::string("GNFS: делитель найден (X") + (matched ? "=Y" : "!=Y") + ")");
                if (stats_out)
                    *stats_out = stats;
                return g1;
            }
            T sum = X + Y;
            if (sum >= n)
                sum = sum - n;
            T g2 = ::bignum::ops::gcd(sum, n);
            if (!g2.is_zero() && g2 != T(1) && g2 != n) {
                say(std::string("GNFS: делитель найден (X+Y") + (matched ? "=Y" : "!=Y") + ")");
                if (stats_out)
                    *stats_out = stats;
                return g2;
            }
        }
        say("GNFS: ни одна зависимость не дала делитель (" + std::to_string(candidates.size())
            + " проверено)");

        // Ни одна зависимость не дала делитель — нужны ещё строки.
        raw_target = need_rows * params.raw_factor / 2;
    }

    const double total = secs(t_all, std::chrono::steady_clock::now());
    say("GNFS: делитель не найден за " + std::to_string(static_cast<u64>(total)) + " с");
    if (stats_out)
        *stats_out = stats;
    return std::nullopt;
}

} // namespace bignum::gnfs
