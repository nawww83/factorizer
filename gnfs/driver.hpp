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
#include "lanczos.hpp"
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
                                                  const FactorBase &fb,
                                                  const std::vector<long double> &real_roots,
                                                  u32 &ncols_out, bool lc_parity = false)
{
    const u32 R = static_cast<u32>(fb.rat.size());
    const u32 A = static_cast<u32>(fb.alg.size());
    const u32 Q = static_cast<u32>(fb.qcb.size());
    const u32 sign_alg = 1 + R;
    // Знаковые характеры действительных вложений: у квадрата в Z[alpha] все
    // r1 образов положительны, а их произведение равно знаку нормы (столбец
    // sign_alg). Формально последний столбец зависим от sign_alg, но при
    // неунитарном f с большим перекосом коэффициентов Дюран--Кернер может
    // найти меньше r1 корней, и тогда выбрасывать «лишний» столбец нельзя:
    // вместе с ним теряется знак потерянного корня. Один лишний столбец из
    // десятков тысяч ничего не стоит.
    const u32 EMB = real_roots.empty() ? 0u : static_cast<u32>(real_roots.size());
    const u32 emb_off = 2 + R;
    const u32 afb_off = emb_off + EMB;
    const u32 qcb_off = afb_off + A;
    // Лишний столбец чётности для неунитарного полинома: норма a-b*alpha
    // равна F(a,b)/c_d, и произведение по зависимости — квадрат только при
    // чётном числе строк (c_d^k квадрат при чётном k).
    const u32 lc_off = qcb_off + Q;
    ncols_out = lc_off + (lc_parity ? 1u : 0u);

    std::vector<std::vector<u32>> rows;
    rows.reserve(rels.size());
    for (size_t ri = 0; ri < rels.size(); ++ri) {
        // Сборка матрицы — самая долгая часть после фильтра (легендры по QCB,
        // знаки вложений на каждый двучлен), поэтому здесь тоже нужна
        // периодическая проверка остановки.
        if ((ri & 0xFFF) == 0 && stop_requested())
            return rows;
        const auto &rel = rels[ri];
        std::vector<u32> cols;
        cols.reserve(rel.rat_idx.size() + rel.alg_idx.size() + Q + 4);
        if (rel.rat_neg)
            cols.push_back(0);
        for (size_t i = 0; i < rel.rat_idx.size(); ++i)
            if (rel.rat_pow[i] & 1u)
                cols.push_back(1 + rel.rat_idx[i]);
        if (rel.alg_neg)
            cols.push_back(sign_alg);
        for (u32 k = 0; k < EMB; ++k) {
            const long double root = real_roots[k];
            bool neg = false;
            for (const auto &ab : rel.ab) {
                const long double v =
                    static_cast<long double>(ab.first) - static_cast<long double>(ab.second) * root;
                if (v < 0.0L)
                    neg = !neg;
            }
            if (neg)
                cols.push_back(emb_off + k);
        }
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
        // Норма строки фильтра равна (произведение F исходных пар) / c_d^{k},
        // где k — число исходных пар в строке (Relation::ab). Для квадрата
        // произведения по зависимости нужно, чтобы суммарное k было чётным.
        if (lc_parity && (rel.ab.size() & 1u))
            cols.push_back(lc_off);
        std::sort(cols.begin(), cols.end());
        // Свёртка по ЧЁТНОСТИ, а не unique: столбец должен остаться, только
        // если встречается нечётное число раз. unique оставлял одну копию из
        // двух и терял чётность — СЛАУ после этого выдавала «зависимости»,
        // которые не являются квадратами, и извлечение корня срывалось.
        {
            size_t w = 0;
            for (size_t i = 0; i < cols.size();) {
                size_t j = i;
                while (j < cols.size() && cols[j] == cols[i])
                    ++j;
                if ((j - i) & 1u)
                    cols[w++] = cols[i];
                i = j;
            }
            cols.resize(w);
        }
        rows.push_back(std::move(cols));
    }
    return rows;
}

// Проверка зависимости ДО извлечения корня: чётность показателей по
// рациональной и алгебраической ФБ, знаки норм и характеры действительных
// вложений. Сжатие СЛАУ (SGE) иногда возвращает зависимость с «хвостом»
// нечётных показателей — произведение такой строки не квадрат, корень
// заведомо не извлечётся, а lift_root на 200 битах стоит минуты. Поэтому
// дешёвая (несколько десятков тысяч операций) проверка отсеивает такие
// кандидаты до дорогой стадии. QCB не проверяем: он считается по парам и
// сам отсекается в algebraic_y (быстрая проверка квадратичности mod q).
inline bool dep_parity_ok(const std::vector<const Relation *> &dep, const FactorBase &fb,
                          const std::vector<long double> &real_roots, bool lc_parity = false)
{
    // Неунитарный f: произведение по зависимости квадрат только при чётном
    // числе пар (норма строки = prod F / c_d^{число пар}), а от чётности P
    // зависит и степень c_d^L, домножающая корень (см. lc_scale_exp).
    if (lc_parity) {
        size_t pairs = 0;
        for (const Relation *r : dep)
            pairs += r->ab.size();
        if (pairs & 1u)
            return false;
    }
    const u32 sign_alg = 1 + static_cast<u32>(fb.rat.size());
    const u32 emb_off = 2 + static_cast<u32>(fb.rat.size());
    const u32 EMB = real_roots.empty() ? 0u : static_cast<u32>(real_roots.size());
    std::vector<u32> cols;
    size_t est = 0;
    for (const Relation *r : dep)
        est += r->rat_idx.size() + r->alg_idx.size() + EMB + 2;
    cols.reserve(est + fb.qcb.size());
    for (const Relation *r : dep) {
        if (r->rat_neg)
            cols.push_back(0);
        for (size_t i = 0; i < r->rat_idx.size(); ++i)
            if (r->rat_pow[i] & 1u)
                cols.push_back(1 + r->rat_idx[i]);
        if (r->alg_neg)
            cols.push_back(sign_alg);
        for (size_t i = 0; i < r->alg_idx.size(); ++i)
            if (r->alg_pow[i] & 1u)
                cols.push_back(2 + static_cast<u32>(fb.rat.size()) + EMB + r->alg_idx[i]);
        for (u32 k = 0; k < EMB; ++k) {
            const long double root = real_roots[k];
            bool neg = false;
            for (const auto &ab : r->ab) {
                const long double v =
                    static_cast<long double>(ab.first) - static_cast<long double>(ab.second) * root;
                if (v < 0.0L)
                    neg = !neg;
            }
            if (neg)
                cols.push_back(emb_off + k);
        }
    }
    // Характеры QCB: если хотя бы один нетривиален, алгебраическая сторона
    // заведомо не квадрат, и lift_root не сойдётся ни при какой точности.
    for (size_t k = 0; k < fb.qcb.size(); ++k) {
        const u32 q = fb.qcb[k].first;
        const u32 s = fb.qcb[k].second;
        bool bit = false;
        for (const Relation *r : dep) {
            for (const auto &ab : r->ab) {
                i64 am = ab.first % static_cast<i64>(q);
                if (am < 0)
                    am += static_cast<i64>(q);
                const u64 bs = static_cast<u64>(ab.second) * s % q;
                const u64 v = (static_cast<u64>(am) + q - bs) % q;
                if (legendre_symbol64(v, q) == -1)
                    bit = !bit;
            }
        }
        if (bit)
            cols.push_back(emb_off + EMB + static_cast<u32>(fb.alg.size()) + static_cast<u32>(k));
    }
    // Большие простые: строка фильтра должна быть сокращена по ним полностью.
    // Если по какому-то ключу (простое справа, идеал (q,s) слева) суммарный
    // показатель нечётный, идеал не сократился и произведение не квадрат —
    // корень заведомо не извлечётся (compute_sqrt вернёт пусто после подъёма).
    {
        std::unordered_map<u64, unsigned char> lp;
        for (const Relation *r : dep) {
            for (const auto &e : r->lp_rat)
                lp[static_cast<u64>(e.first)] ^= static_cast<unsigned char>(e.second & 1u);
            for (const auto &e : r->lp_alg)
                lp[e.first | (1ull << 63)] ^= static_cast<unsigned char>(e.second & 1u);
        }
        for (const auto &kv : lp)
            if (kv.second)
                return false;
    }
    std::sort(cols.begin(), cols.end());
    for (size_t i = 0; i + 1 < cols.size();) {
        if (cols[i] == cols[i + 1]) {
            i += 2; // пара сокращается
        } else {
            return false; // нечётный показатель
        }
    }
    return (cols.size() % 2u) == 0u;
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
    // Область для оценки норм должна совпадать с реальной областью решета:
    // |a|, b ~ params.sieve_A (а не 2^(bits/4d), как было раньше — при таком
    // масштабе оценка сводилась к шуму младшего коэффициента).
    const u32 sample_scale =
        std::clamp<u32>(static_cast<u32>(std::bit_width(params.sieve_A)), 8u, 18u);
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
    const u32 EMB =
        model.real_roots.empty() ? 0u : static_cast<u32>(model.real_roots.size());
    // Неунитарный полином: нужен столбец чётности числа пар P (см.
    // build_matrix). Проективные идеалы (p | c_d) в матрицу не пишутся: по
    // зависимости они дают J^-P, а это квадрат только при чётном P. Условие
    // включаем при любом c_d != 1 — лишний столбец дешевле, чем потеря
    // корректности на c_d, являющемся полным квадратом.
    const bool lc_parity = !(model.coeffs.back() == T(1));
    const size_t columns = 2 + R + A + Q + EMB + (lc_parity ? 1u : 0u);
    stats.columns = columns;
    const size_t need_rows = columns + columns / 10 + 64;
    say("GNFS: нужно полных строк " + std::to_string(need_rows) + " (столбцов "
        + std::to_string(columns) + ")");

    const std::vector<Relation> *full = nullptr;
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
    // Область решета: |a| <= A, b <= B с перекосом A/B = skew (модель
    // полинома). При skew = 1 это прежний квадрат A = B. Площадь области
    // (и число ячеек на полосу) сохраняем: A растёт как sqrt(skew), B
    // уменьшается так же.
    const double skew = (model.skew > 0.0) ? model.skew : 1.0;
    const double skew_sqrt = std::sqrt(skew);
    u32 region_scale = params.sieve_A; // масштаб B
    u32 region_a = static_cast<u32>(
        std::lround(static_cast<double>(region_scale) * skew_sqrt));
    u32 region_b = 1; // следующее b, которое надо просеять
    // Максимальная ширина полосы A из памяти: W = 2A+1, на поток нужно
    // 2*(2A+1) u16 под логи и (2A+1) байт под отметки. 2^21 не хватало
    // 300-битному прогону: special-q исчерпывал q при нехватке ~21% строк,
    // а линейный fallback упирался в предел области на 256794/262389.
    // 2^23 при 16 рабочих потоках — около 1.3 ГБ, что допустимо.
    const u32 kRegionAMax = 1u << 23;
    const u32 kRegionScaleMax = std::max<u32>(
        1u, static_cast<u32>(static_cast<double>(kRegionAMax) / skew_sqrt));
    FilterEngine engine;

    // --- специальное решето -------------------------------------------------
    // Отдельный источник соотношений: перебираем простые q выше алгебраической
    // факторной базы, для каждого просеиваем по решётке идеала (q,s). Такие
    // соотношения содержат ровно одно большое простое (сам q), поэтому фильтр
    // склеивает их попарно. Выше 210 бит special-q включён по умолчанию:
    // линейное решето там упирается в предел L^d (нужны 4+ полос), а special-q
    // даёт строки без роста области. Ниже 210 бит замеры говорят обратное:
    // 160 бит — линейное 67 с против 592 с у special-q, 200 бит — 604 с против
    // 1194 с (см. gnfs/README.md, этап 6). GNFS_SQ / GNFS_NO_SQ принудительно
    // включают и выключают режим.
    const u32 nbits = n.bit_width();
    bool use_sq = (nbits > 210);
    if (std::getenv("GNFS_SQ") != nullptr)
        use_sq = true;
    if (std::getenv("GNFS_NO_SQ") != nullptr)
        use_sq = false;
    bool sq_ready = false;
    if (use_sq) {
        // Нижняя граница q — сразу за алгебраической ФБ: q должно быть больше
        // всех простых базы, иначе идеал (q,s) не с чем склеивать.
        u32 qlo = params.bound_alg;
        if (qlo >= 0x7FFFFFFFu)
            qlo = 0x3FFFFFFFu;
        ++qlo;
        const size_t sq_target = need_rows + need_rows / 10 + 64;
        // q — это простое специального идеала, поэтому далеко за lp_alg оно
        // уже почти бесполезно; для небольших lp_alg оставляем запас 32*AFB.
        const u64 sq_qmax = std::min<u64>(
            0x7FFFFFFFULL,
            std::max<u64>(static_cast<u64>(params.lp_alg),
                          static_cast<u64>(params.bound_alg) * 32ull));
        // Останавливаемся, если несколько окон подряд добавляют меньше 1%
        // нужных строк (но не меньше 256): на успешных прогонах 224 бит
        // последние окна дают ~3000-4700 полных строк из ~138000, а на
        // 256 битах выход падает ниже порога задолго до конца диапазона q.
        const size_t sq_min_gain = std::max<size_t>(256, need_rows / 100);
        // На числах >=240 бит special-q идёт с RLP=1: отношение сырых строк к
        // полным ~12-16, поэтому копим большой батч в плоском CSR-пуле
        // FilterEngine (листья ~40 байт/строка) и лишь затем запускаем
        // графовый reduce(). На 210..240 бит (RLP=0) фильтруем по-прежнему
        // после каждого окна q, чтобы не копить лишние сырые строки.
        const double sq_raw_factor = [] {
            if (const char *e = std::getenv("GNFS_SQ_RAW_FACTOR"))
                return std::strtod(e, nullptr);
            return -1.0;
        }();
        const double sq_factor =
            (sq_raw_factor > 0.0) ? sq_raw_factor : (nbits >= 240 ? 12.0 : 1.1);
        const size_t sq_batch_raw = std::max<size_t>(
            sq_target, static_cast<size_t>(need_rows * sq_factor));
        size_t pending_raw = 0;
        size_t raw_since_prune = 0;
        size_t full_before_batch = engine.full_count();
        int empty_rounds = 0;
        int low_gain_rounds = 0;
        auto flush_special_q = [&](u32 qhi) {
            if (pending_raw == 0)
                return;
            const auto tf = std::chrono::steady_clock::now();
            engine.reduce();
            stats.filter_seconds += secs(tf, std::chrono::steady_clock::now());
            stats.filtered_relations = engine.full_count();
            const size_t full_after = engine.full_count();
            const size_t gained =
                full_after > full_before_batch ? full_after - full_before_batch : 0;
            if (gained < sq_min_gain)
                ++low_gain_rounds;
            else
                low_gain_rounds = 0;
            say("GNFS: special-q: q до " + std::to_string(qhi) + ", сырых "
                + std::to_string(stats.raw_relations) + ", полных "
                + std::to_string(full_after) + " / " + std::to_string(need_rows));
            pending_raw = 0;
            full_before_batch = full_after;
        };
        for (int i = 0; i < 400 && engine.full_count() < need_rows; ++i) {
            if (stop_requested())
                return std::nullopt;
            if (qlo > sq_qmax) {
                say("GNFS: special-q: диапазон q исчерпан");
                break;
            }
            // Окно q растёт вместе с q, но не больше 2^22: иначе одно окно
            // начинает занимать часы и перекрывает уже бесполезный диапазон.
            const u32 win = std::min<u32>(
                1u << 22, std::max<u32>(1u << 16, qlo / 8));
            const u32 qhi = static_cast<u32>(
                std::min<u64>(sq_qmax, static_cast<u64>(qlo) + win));
            const auto tq = std::chrono::steady_clock::now();
            GnfsSieve<T> sqs(n, model, params, fb);
            std::vector<Relation> batch = sqs.run_special_q(sq_target, qlo, qhi, status_cb);
            const size_t got = batch.size();
            stats.raw_relations += got;
            stats.sieve_seconds += secs(tq, std::chrono::steady_clock::now());
            if (got == 0)
                ++empty_rounds;
            else
                empty_rounds = 0;
            const auto tf = std::chrono::steady_clock::now();
            engine.add_all(batch);
            stats.filter_seconds += secs(tf, std::chrono::steady_clock::now());
            pending_raw += got;
            raw_since_prune += got;
            if (raw_since_prune >= 500000) {
                const auto tp = std::chrono::steady_clock::now();
                engine.prune_singletons();
                stats.filter_seconds += secs(tp, std::chrono::steady_clock::now());
                raw_since_prune = 0;
            }
            const bool q_done = (qhi >= sq_qmax || qhi >= 0x7FFFFFFFu);
            if (pending_raw >= sq_batch_raw || q_done || empty_rounds >= 6
                || low_gain_rounds >= 3) {
                flush_special_q(qhi);
            }
            if (q_done) {
                say("GNFS: special-q: диапазон q исчерпан");
                break;
            }
            qlo = qhi + 1;
            if (low_gain_rounds >= 3) {
                say("GNFS: special-q: выход упал, остановка");
                break;
            }
            if (empty_rounds >= 6) {
                say("GNFS: special-q: перестало давать соотношения");
                break;
            }
        }
        if (pending_raw > 0)
            flush_special_q(qlo > 0 ? qlo - 1 : 0);
        sq_ready = engine.full_count() >= need_rows;
    }

    for (int round = 0; round < 40; ++round) {
        if (stop_requested())
            return std::nullopt;
        if (!sq_ready) {
            const auto t0 = std::chrono::steady_clock::now();
            GnfsParams round_params = params;
            round_params.sieve_A = region_a;
            GnfsSieve<T> sieve(n, model, round_params, fb);
            // Полосу по b держим в согласии с перекосом: B = A / skew. При
            // больших b нормы растут как b^(d-1) на малых корнях.
            const u32 round_max_b =
                std::min(max_b, std::max<u32>(
                                    1u, static_cast<u32>(std::lround(
                                            static_cast<double>(region_scale) / skew_sqrt))));
            std::vector<Relation> batch = sieve.run(raw_target, round_max_b, status_cb, region_b);
            const size_t got = batch.size();
            stats.raw_relations += got;
            stats.sieve_seconds += secs(t0, std::chrono::steady_clock::now());
            if (stop_requested())
                return std::nullopt;
            region_b = sieve.last_b() + 1;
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
                // Полоса по b кончилась -> расширяем область (и A, и B вдвое).
                if (region_b > round_max_b) {
                    if (region_scale >= kRegionScaleMax) {
                        say("GNFS: решето перестало давать соотношения");
                        break;
                    }
                    region_scale = std::min<u32>(kRegionScaleMax, region_scale * 2);
                    region_a = static_cast<u32>(
                        std::lround(static_cast<double>(region_scale) * skew_sqrt));
                    say("GNFS: область решета расширена до |a| <= 2^"
                        + std::to_string(static_cast<u32>(std::bit_width(region_a)) - 1)
                        + ", b <= " + std::to_string(region_scale)
                        + " (просено b до " + std::to_string(region_b - 1) + ")");
                    continue;
                }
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
        } // !sq_ready

        // Остановку проверяем на каждой границе стадии: materialize миллионов
        // соотношений, сборка матрицы и СЛАУ — это секунды-минуты, и без
        // проверок кнопка «Стоп» на них не реагирует.
        if (stop_requested())
            return std::nullopt;
        full = &engine.full();

        // --- матрица и СЛАУ -------------------------------------------------
        u32 ncols = 0;
        auto rows = build_matrix<T>(*full, fb, model.real_roots, ncols, lc_parity);
        if (stop_requested())
            return std::nullopt;
        if (const char *dump = std::getenv("GNFS_DUMP_MATRIX")) {
            // Отладочный дамп: каждая строка — число столбцов, затем индексы.
            if (FILE *f = std::fopen(dump, "wb")) {
                const u32 nr = static_cast<u32>(rows.size());
                std::fwrite(&nr, 4, 1, f);
                std::fwrite(&ncols, 4, 1, f);
                for (const auto &r : rows) {
                    const u32 n = static_cast<u32>(r.size());
                    std::fwrite(&n, 4, 1, f);
                    if (n)
                        std::fwrite(r.data(), 4, n, f);
                }
                std::fclose(f);
                say("GNFS: матрица выгружена в " + std::string(dump) + " ("
                    + std::to_string(nr) + " x " + std::to_string(ncols) + ")");
            }
        }
        // Сколько строк вообще имеет непустую историю (диагностика СЛАУ).
        {
            size_t zeros = 0;
            for (size_t i = 0; i < rows.size(); ++i) {
                if (rows[i].empty())
                    ++zeros;
                if ((i & 0xFFF) == 0 && stop_requested())
                    return std::nullopt;
            }
            say("GNFS: СЛАУ: пустых строк " + std::to_string(zeros) + " из "
                + std::to_string(rows.size()));
        }
        const auto t2 = std::chrono::steady_clock::now();
        LaResult la;
        bool solved = false;
        // Блочный Ланцош: O((nrows/64)*nnz) без плотной матрицы, СЛАУ в ~10 раз
        // быстрее плотной. После ускорения sqrt (Карацуба в rq_mul) он выгоден
        // по всему конвейеру на больших матрицах, но размер его зависимостей
        // заметно гуляет, а sqrt растёт с ним; на 128–160 битах это качели с
        // плотной СЛАУ. Поэтому сам включается только с ~80k столбцов (176+
        // бит), где плотная СЛАУ уже дороже разброса sqrt. GNFS_LANCZOS=1
        // форсирует Ланцош, GNFS_NO_LANCZOS=1 — плотный.
        const bool want_lanczos =
            std::getenv("GNFS_NO_LANCZOS") == nullptr
            && (std::getenv("GNFS_LANCZOS") != nullptr || ncols >= 80000);
        if (want_lanczos) {
            const u32 hw = std::thread::hardware_concurrency();
            const u32 threads = hw ? hw : 1;
            // Сжатие перед Ланцошем по умолчанию включено для больших матриц
            // (>100 000 столбцов): без SGE блочный Ланцош получает вдвое
            // более плотную матрицу. GNFS_LANCZOS_SGE=0/1 и
            // GNFS_NO_LANCZOS_SGE позволяют переопределить для замеров.
            bool lanczos_sge = ncols >= 100000;
            if (const char *e = std::getenv("GNFS_LANCZOS_SGE"))
                lanczos_sge = std::atoi(e) != 0;
            if (std::getenv("GNFS_NO_LANCZOS_SGE") != nullptr)
                lanczos_sge = false;
            const auto ts = std::chrono::steady_clock::now();
            SgeCore core;
            const std::vector<std::vector<u32>> *lanc_rows = &rows;
            u32 lanc_cols = ncols;
            if (lanczos_sge) {
                core = sge_core(sge_compress(rows, ncols));
                lanc_rows = &core.rows;
                lanc_cols = static_cast<u32>(core.cols);
                if (status_cb)
                    status_cb("GNFS: Ланцош: после сжатия "
                              + std::to_string(core.rows.size()) + " строк x "
                              + std::to_string(core.cols) + " столбцов (вход "
                              + std::to_string(rows.size()) + " x " + std::to_string(ncols)
                              + ") за "
                              + std::to_string(static_cast<u64>(
                                    secs(ts, std::chrono::steady_clock::now())))
                              + " с");
            }
            std::vector<std::vector<u32>> merged;
            if (lanc_rows->size() > lanc_cols && lanc_cols > 0) {
                for (int attempt = 0; attempt < 3 && merged.size() < 8; ++attempt) {
                    auto blr = block_lanczos(*lanc_rows, lanc_cols, 8, threads, status_cb);
                    if (!blr)
                        continue;
                    for (auto &d : blr->deps) {
                        if (merged.size() >= 8)
                            break;
                        // Индексы строк относятся к матрице Ланцоша: при сжатии
                        // разворачиваем их обратно в исходные соотношения.
                        std::vector<u32> dep = lanczos_sge ? sge_expand_dep(core, d)
                                                           : std::move(d);
                        if (dep.empty())
                            continue;
                        bool dup = false;
                        for (const auto &e : merged)
                            if (e == dep) {
                                dup = true;
                                break;
                            }
                        if (!dup)
                            merged.push_back(std::move(dep));
                    }
                }
            }
            if (!merged.empty()) {
                la.deps = std::move(merged);
                la.rows = rows.size();
                la.cols = ncols;
                solved = true;
                say("GNFS: СЛАУ: блочный Ланцош дал " + std::to_string(la.deps.size())
                    + " зависимостей");
            }
        }
        if (!solved) {
            Gf2Solver solver;
            solver.status_cb = status_cb;
            la = solver.solve(std::move(rows), ncols, 8);
        }
        stats.la_seconds += secs(t2, std::chrono::steady_clock::now());
        if (stop_requested())
            return std::nullopt;

        say("GNFS: СЛАУ: зависимостей " + std::to_string(la.deps.size()) + " за "
            + std::to_string(static_cast<u64>(stats.la_seconds)) + " с");
        if (la.deps.empty()) {
            raw_target = need_rows * params.raw_factor;
            continue;
        }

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
            say("GNFS: корень: кандидат " + std::to_string(k + 1) + " / "
                + std::to_string(candidates.size()) + " (" + std::to_string(candidates[k].size())
                + " строк)");
            const auto t3 = std::chrono::steady_clock::now();
            std::vector<const Relation *> dep;
            dep.reserve(candidates[k].size());
            for (u32 idx : candidates[k]) {
                if (idx >= full->size())
                    continue;
                dep.push_back(&(*full)[idx]);
            }
            if (dep.empty())
                continue;
            if (!dep_parity_ok(dep, fb, model.real_roots, lc_parity)) {
                say("GNFS: корень: кандидат " + std::to_string(k + 1)
                    + " отброшен (нечётные показатели)");
                continue;
            }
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
            if (std::getenv("GNFS_DBG_SQRT"))
                std::fprintf(stderr, "DBG dep: rows=%zu matched=%d Xbits=%u Ybits=%u\n", dep.size(),
                             static_cast<int>(matched), X.bit_width(), Y.bit_width());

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
