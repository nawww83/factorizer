#pragma once

// ---------------------------------------------------------------------------
// gnfs/lanczos.hpp — блочный Ланцош над GF(2) (Монтгомери, EUROCRYPT'95).
//
// Задача: дана разреженная матрица M (nrows x ncols) над GF(2), строки —
// соотношения, столбцы — чётности простых/знаков/характеров. Нужны векторы x
// с M^T x = 0 (подмножества строк, XOR которых даёт нулевую строку).
//
// Плотное исключение в la.hpp стоит O(ncols^2/64) памяти и времени; здесь мы
// работаем с A = M M^T, НЕ храня её: нужны только M и M^T (обе — проходы по
// разреженным строкам). Память O(nrows + ncols) слов, время
// O((nrows/64) * nnz): шестьдесят четыре вектора едут в битах одного слова.
//
// Обозначения (как в статье): блок n x 64 хранится как массив u64 по одному
// слову на строку/столбец, дорожка j — вектор номер j. Матрица 64x64 — массив
// из 64 слов, слово l — строка l. dot(P,Q) = P^T Q, mul(P,Q) = P Q.
//
// Итерация (18)-(20) статьи: V_{i+1} = A V_i S_i S_i^T + V_i D + V_{i-1} E +
// V_{i-2} F, где S_i выбирает подпространство, на котором T_i = V_i^T A V_i
// обратима (над GF(2) она почти всегда вырождена — в этом и смысл блочного
// метода). В конце X = Y + sum V_i Winv_i V_i^T V_0, и из 128 кандидатов (дорожки
// X и последнего V) небольшим плотным исключением отбираются комбинации,
// которые M действительно обнуляет: ядро A = M M^T шире ядра M^T, потому что
// над GF(2) вектор может быть ортогонален сам себе.
//
// ВАЖНО (перед итерацией): строки, задевающие синглетон (столбец веса 1), ни в
// одну зависимость войти не могут. Без их удаления итерация на реальных
// матрицах NFS вырождается: разреженная часть почти не даёт ядра, и весь
// 64-мерный бюджет уходит в «спурийные» направления ядра A, ортогональные
// ядру M^T. Поэтому синглетоны вычищаются заранее (как и в la.hpp), а индексы
// найденных зависимостей переводятся обратно в исходные строки.
//
// Реализация следует проверенной ссылке (rump/gf2.rs); каждая зависимость
// проверяется на M^T x = 0, при неудаче — nullopt (сигнал плотному решателю).
// ---------------------------------------------------------------------------

#include "common.hpp"

#include <condition_variable>

namespace bignum::gnfs {

namespace bl {

using Small = std::array<u64, 64>;

// P * Q для матриц 64x64 над GF(2).
inline Small small_mul(const Small &p, const Small &q)
{
    Small out{};
    for (size_t l = 0; l < 64; ++l) {
        u64 bits = p[l];
        u64 total = 0;
        while (bits) {
            const u32 lane = static_cast<u32>(std::countr_zero(bits));
            bits &= bits - 1;
            total ^= q[lane];
        }
        out[l] = total;
    }
    return out;
}

// Байтовые таблицы для умножения слова на фиксированную матрицу 64x64:
// восемь таблиц по 256 слов, выбор байтом — восемь XOR вместо ~32.
struct SmallProduct
{
    u64 by_byte[8][256]{};

    void build(const Small &m)
    {
        std::memset(by_byte, 0, sizeof(by_byte));
        for (u32 byte = 0; byte < 8; ++byte) {
            for (u32 sel = 1; sel < 256; ++sel) {
                const u32 low = sel & (sel - 1);
                const u32 lane = static_cast<u32>(std::countr_zero(static_cast<u32>(sel)));
                by_byte[byte][sel] = by_byte[byte][low] ^ m[byte * 8 + lane];
            }
        }
    }

    u64 apply(u64 v) const
    {
        u64 total = 0;
        for (u32 byte = 0; byte < 8; ++byte) {
            total ^= by_byte[byte][v & 0xff];
            v >>= 8;
        }
        return total;
    }
};

inline void plus_identity(Small &p)
{
    for (u32 lane = 0; lane < 64; ++lane)
        p[lane] ^= 1ULL << lane;
}

// Montgomery, figure 1: выбирает S_i (маска дорожек) и строит Winv_i.
// Дорожки, не входившие в S_{i-1}, пробуются первыми: иначе итерация
// перестанет покрывать новое пространство.
inline Small invert(const Small &t, u64 previous, u64 &selected_out)
{
    u32 order[64];
    u32 head = 0, tail = 63;
    for (u32 lane = 0; lane < 64; ++lane) {
        if ((previous >> lane) & 1)
            order[tail--] = lane;
        else
            order[head++] = lane;
    }

    Small left = t;
    Small right{};
    for (u32 lane = 0; lane < 64; ++lane)
        right[lane] = 1ULL << lane;
    u64 selected = 0;

    for (u32 step = 0; step < 64; ++step) {
        const u32 column = order[step];
        int pivot = -1;
        for (u32 k = step; k < 64; ++k) {
            if ((left[order[k]] >> column) & 1) {
                pivot = static_cast<int>(k);
                break;
            }
        }
        if (pivot >= 0) {
            const u32 k = static_cast<u32>(pivot);
            if (order[k] != column) {
                std::swap(left[column], left[order[k]]);
                std::swap(right[column], right[order[k]]);
            }
            selected |= 1ULL << column;
            for (u32 row = 0; row < 64; ++row) {
                if (row != column && ((left[row] >> column) & 1)) {
                    left[row] ^= left[column];
                    right[row] ^= right[column];
                }
            }
        } else {
            // Пивота в матричной половине нет: дорожка не входит в S,
            // вычищаем её и из обратной половины.
            u32 k = step;
            for (u32 j = step; j < 64; ++j) {
                if ((right[order[j]] >> column) & 1) {
                    k = j;
                    break;
                }
            }
            if (order[k] != column) {
                std::swap(left[column], left[order[k]]);
                std::swap(right[column], right[order[k]]);
            }
            for (u32 row = 0; row < 64; ++row) {
                if (row != column && ((right[row] >> column) & 1)) {
                    left[row] ^= left[column];
                    right[row] ^= right[column];
                }
            }
            left[column] = 0;
            right[column] = 0;
        }
    }

    for (u32 lane = 0; lane < 64; ++lane) {
        if (((selected >> lane) & 1) == 0)
            right[lane] = 0;
        right[lane] &= selected;
    }
    selected_out = selected;
    return right;
}

// P^T Q: дорожка i результата — XOR строк Q[l] по установленным битам i в P[l].
struct Dot
{
    Small m{};

    void add(u64 p, u64 q)
    {
        while (p) {
            const u32 lane = static_cast<u32>(std::countr_zero(p));
            p &= p - 1;
            m[lane] ^= q;
        }
    }
};

// Пул потоков с повторным использованием: итераций тысячи, создавать потоки
// на каждую слишком дорого.
class ThreadPool
{
public:
    explicit ThreadPool(u32 nthreads) : m_n(nthreads)
    {
        if (m_n <= 1)
            return;
        m_workers.reserve(m_n - 1);
        for (u32 t = 1; t < m_n; ++t)
            m_workers.emplace_back([this, t]() { worker(t); });
    }

    ~ThreadPool()
    {
        {
            std::lock_guard<std::mutex> lk(m_mutex);
            m_stop = true;
            ++m_gen;
        }
        m_cv.notify_all();
        for (auto &w : m_workers)
            if (w.joinable())
                w.join();
    }

    u32 size() const { return m_n; }

    // Выполняет fn(t) для t = 0 .. m_n-1 и ждёт завершения. Поток 0 — текущий.
    void run(const std::function<void(u32)> &fn)
    {
        if (m_n <= 1) {
            fn(0);
            return;
        }
        {
            std::lock_guard<std::mutex> lk(m_mutex);
            m_job = &fn;
            m_done = 0;
            ++m_gen;
        }
        m_cv.notify_all();
        fn(0);
        std::unique_lock<std::mutex> lk(m_mutex);
        m_done_cv.wait(lk, [this]() { return m_done + 1 >= m_n; });
        m_job = nullptr;
    }

private:
    void worker(u32 t)
    {
        u64 seen = 0;
        for (;;) {
            const std::function<void(u32)> *job = nullptr;
            {
                std::unique_lock<std::mutex> lk(m_mutex);
                m_cv.wait(lk, [this, &seen]() { return m_gen != seen; });
                seen = m_gen;
                if (m_stop)
                    return;
                job = m_job;
            }
            if (job)
                (*job)(t);
            {
                std::lock_guard<std::mutex> lk(m_mutex);
                ++m_done;
            }
            m_done_cv.notify_one();
        }
    }

    u32 m_n = 1;
    std::vector<std::thread> m_workers;
    std::mutex m_mutex;
    std::condition_variable m_cv;
    std::condition_variable m_done_cv;
    const std::function<void(u32)> *m_job = nullptr;
    u64 m_gen = 0;
    u32 m_done = 0;
    bool m_stop = false;
};

// --- плотное исключение над маленьким набором векторов -------------------
// Ищет линейные зависимости среди rows (каждый — битовый вектор длины ncols).
// Возвращает для каждой зависимости список индексов строк.
inline std::vector<std::vector<u32>> small_row_dependencies(
    const std::vector<std::vector<u64>> &rows, u32 ncols)
{
    const size_t words = (static_cast<size_t>(ncols) + 63) / 64;
    const size_t id_words = (rows.size() + 63) / 64;
    std::vector<std::vector<u64>> red;
    std::vector<u32> pivot_of_row;
    std::vector<std::vector<u32>> deps;

    for (size_t r = 0; r < rows.size(); ++r) {
        std::vector<u64> cur(words + id_words, 0);
        const size_t copy = std::min(words, rows[r].size());
        std::copy(rows[r].begin(), rows[r].begin() + copy, cur.begin());
        cur[words + r / 64] |= 1ULL << (r % 64);

        bool inserted = false;
        size_t w0 = 0;
        for (;;) {
            while (w0 < words && cur[w0] == 0)
                ++w0;
            if (w0 == words)
                break;
            const u32 pivot = static_cast<u32>(w0 * 64 + std::countr_zero(cur[w0]));
            int which = -1;
            for (size_t i = 0; i < red.size(); ++i) {
                if (pivot_of_row[i] == pivot) {
                    which = static_cast<int>(i);
                    break;
                }
            }
            if (which < 0) {
                pivot_of_row.push_back(pivot);
                red.push_back(std::move(cur));
                inserted = true;
                break;
            }
            const auto &b = red[static_cast<size_t>(which)];
            for (size_t w = 0; w < words + id_words; ++w)
                cur[w] ^= b[w];
        }
        if (inserted)
            continue;
        std::vector<u32> comb;
        for (size_t i = 0; i < rows.size(); ++i)
            if ((cur[words + i / 64] >> (i % 64)) & 1)
                comb.push_back(static_cast<u32>(i));
        if (!comb.empty())
            deps.push_back(std::move(comb));
    }
    return deps;
}

// Удаляет строки, задевающие столбцы веса 1 (итеративно, до неподвижной
// точки). Такие строки не могут входить ни в одну зависимость, а их присутствие
// ломает сходимость блочного Ланцоша. orig получает исходные индексы оставшихся
// строк по порядку; ncols_eff — число реально занятых столбцов после удаления
// (столбцы перенумеровываются подряд, чтобы не тащить пустые).
inline std::vector<std::vector<u32>> prune_singleton_rows(
    const std::vector<std::vector<u32>> &rows, u32 ncols, std::vector<u32> &orig,
    u32 &ncols_eff)
{
    const size_t n = rows.size();
    std::vector<std::vector<u32>> col_rows(ncols);
    std::vector<u32> col_count(ncols, 0);
    for (size_t r = 0; r < n; ++r) {
        if ((r & 0xFFF) == 0 && stop_requested())
            return {}; // пустая матрица: вызывающий сразу вернёт «нет данных»
        for (u32 c : rows[r]) {
            col_rows[c].push_back(static_cast<u32>(r));
            ++col_count[c];
        }
    }

    std::vector<char> alive(n, 1);
    std::vector<u32> stack;
    for (u32 c = 0; c < ncols; ++c)
        if (col_count[c] == 1)
            stack.push_back(c);

    while (!stack.empty()) {
        if ((stack.size() & 0xFFF) == 0 && stop_requested())
            return {};
        const u32 c = stack.back();
        stack.pop_back();
        if (col_count[c] != 1)
            continue;
        u32 victim = UINT32_MAX;
        for (u32 r : col_rows[c])
            if (alive[r]) {
                victim = r;
                break;
            }
        if (victim == UINT32_MAX)
            continue;
        alive[victim] = 0;
        for (u32 d : rows[victim]) {
            if (col_count[d] == 0)
                continue;
            --col_count[d];
            if (col_count[d] == 1)
                stack.push_back(d);
        }
    }

    orig.clear();
    orig.reserve(n);
    for (u32 r = 0; r < n; ++r)
        if (alive[r])
            orig.push_back(r);

    // Сжимаем столбцы: оставляем только занятые, перенумеровываем подряд.
    std::vector<u32> col_map(ncols, UINT32_MAX);
    u32 kept_cols = 0;
    for (u32 r : orig)
        for (u32 c : rows[r])
            if (col_map[c] == UINT32_MAX)
                col_map[c] = kept_cols++;
    ncols_eff = kept_cols;

    std::vector<std::vector<u32>> out;
    out.reserve(orig.size());
    for (u32 r : orig) {
        std::vector<u32> remapped;
        remapped.reserve(rows[r].size());
        for (u32 c : rows[r])
            remapped.push_back(col_map[c]);
        std::sort(remapped.begin(), remapped.end());
        out.push_back(std::move(remapped));
    }
    return out;
}

} // namespace bl

struct LanczosResult
{
    std::vector<std::vector<u32>> deps;
    size_t rows = 0;
    size_t cols = 0;
    size_t iterations = 0;
    bool threads_used = false;
};

// Решает M^T x = 0 блочным Ланцошем. rows — строки матрицы (отсортированные
// списки столбцов). Возвращает до max_deps зависимостей (индексы исходных
// строк). nullopt — сигнал вызвать плотный решатель.
inline std::optional<LanczosResult> block_lanczos(
    const std::vector<std::vector<u32>> &input_rows, u32 ncols, size_t max_deps,
    u32 nthreads, std::function<void(const std::string &)> status_cb)
{
    using namespace bl;
    LanczosResult res;
    res.rows = input_rows.size();
    res.cols = ncols;
    if (input_rows.size() < 2 || ncols == 0)
        return std::nullopt;

    // Синглетоны ломают сходимость на реальных матрицах NFS: удаляем их и
    // запоминаем соответствие индексов, чтобы вернуть зависимости в исходных
    // строках.
    std::vector<u32> orig;
    u32 effective_cols = ncols;
    std::vector<std::vector<u32>> rows =
        prune_singleton_rows(input_rows, ncols, orig, effective_cols);
    ncols = effective_cols;
    if (rows.size() < 2 || rows.size() <= ncols)
        return std::nullopt;

    const size_t n = rows.size();
    const size_t ncols_words = (static_cast<size_t>(ncols) + 63) / 64;

    ThreadPool pool(nthreads);
    res.threads_used = nthreads > 1;

    // A * V = M^T (M V). Храним только M (строки) и блочные буферы.
    // Буферы и полосы потоков выделяются один раз: итераций тысячи, и
    // перевыделение parts (по ncols u64 на поток) на каждой из них заметно.
    std::vector<std::vector<u64>> parts;
    if (pool.size() > 1) {
        parts.resize(pool.size());
        for (auto &p : parts)
            p.assign(ncols, 0);
    }
    auto forward = [&](const std::vector<u64> &v, std::vector<u64> &image) {
        // image[c] ^= v[r] для каждого столбца c строки r.
        if (pool.size() <= 1) {
            std::fill(image.begin(), image.end(), 0);
            for (size_t r = 0; r < n; ++r) {
                const u64 w = v[r];
                if (!w)
                    continue;
                for (u32 c : rows[r])
                    image[c] ^= w;
            }
            return;
        }
        // Параллельно по полосам строк, у каждого потока свой буфер.
        for (auto &p : parts)
            std::fill(p.begin(), p.end(), 0);
        pool.run([&](u32 t) {
            auto &img = parts[t];
            const size_t lo = n * t / pool.size();
            const size_t hi = n * (t + 1) / pool.size();
            for (size_t r = lo; r < hi; ++r) {
                const u64 w = v[r];
                if (!w)
                    continue;
                for (u32 c : rows[r])
                    img[c] ^= w;
            }
        });
        std::fill(image.begin(), image.end(), 0);
        for (const auto &p : parts)
            for (size_t c = 0; c < ncols; ++c)
                image[c] ^= p[c];
    };

    auto backward = [&](const std::vector<u64> &image, std::vector<u64> &out) {
        // out[r] = XOR image[c] по столбцам строки r.
        if (pool.size() <= 1) {
            for (size_t r = 0; r < n; ++r) {
                u64 acc = 0;
                for (u32 c : rows[r])
                    acc ^= image[c];
                out[r] = acc;
            }
            return;
        }
        pool.run([&](u32 t) {
            const size_t lo = n * t / pool.size();
            const size_t hi = n * (t + 1) / pool.size();
            for (size_t r = lo; r < hi; ++r) {
                u64 acc = 0;
                for (u32 c : rows[r])
                    acc ^= image[c];
                out[r] = acc;
            }
        });
    };

    auto apply = [&](const std::vector<u64> &v) {
        std::vector<u64> image(ncols, 0), out(n, 0);
        forward(v, image);
        backward(image, out);
        return out;
    };

    // Случайный стартовый блок.
    u64 seed =
        static_cast<u64>(std::chrono::steady_clock::now().time_since_epoch().count()) | 1;
    auto next_rand = [&seed]() {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        return seed;
    };

    std::vector<u64> x(n), q(n), v0(n), v1(n, 0), v2(n, 0), next(n, 0), av0(n, 0);
    for (size_t r = 0; r < n; ++r)
        x[r] = next_rand();
    if (std::all_of(x.begin(), x.end(), [](u64 w) { return w == 0; }))
        x[0] = 1;

    q = apply(x);
    v0 = q;

    std::vector<u64> image(ncols, 0);
    forward(v0, image);
    Small t0{}, squared{}, projection{};
    {
        std::vector<u64> av(n, 0);
        backward(image, av);
        av0 = av;
        Dot dt, ds, dp;
        for (size_t r = 0; r < n; ++r) {
            dt.add(v0[r], av[r]);
            ds.add(av[r], av[r]);
            dp.add(v0[r], q[r]);
        }
        t0 = dt.m;
        squared = ds.m;
        projection = dp.m;
    }

    Small t1{}, w1i{}, w2i{}, g{};
    u64 mask = ~0ULL;
    const size_t full_blocks = n / 64;
    const size_t ceiling = full_blocks + n / 32 + 1000;
    size_t iterations = 0;
    const auto t_start = std::chrono::steady_clock::now();

    while (std::any_of(t0.begin(), t0.end(), [](u64 w) { return w != 0; })) {
        ++iterations;
        if (iterations > ceiling || stop_requested())
            return std::nullopt;
        if (status_cb && (iterations & 0xFFF) == 0) {
            const double secs = std::chrono::duration<double>(
                                    std::chrono::steady_clock::now() - t_start)
                                    .count();
            status_cb("GNFS: Ланцош: итерация " + std::to_string(iterations) + " / "
                      + std::to_string(full_blocks) + ", "
                      + std::to_string(static_cast<u64>(iterations / std::max(0.001, secs)))
                      + " итер/с");
        }

        const u64 previous = mask;
        u64 next_mask = 0;
        const Small w0i = invert(t0, previous, next_mask);
        const u64 stranded = ~(next_mask | previous);
        if (stranded != 0) {
            bool bad = false;
            for (size_t r = 0; r < n && !bad; ++r)
                if (v1[r] & stranded)
                    bad = true;
            if (bad)
                return std::nullopt; // застой: отдаём плотному решателю
        }
        mask = next_mask;
        if (mask == 0)
            break;

        const Small projected = small_mul(w0i, projection);

        // F = Winv[i-2] (I + T[i-1] Winv[i-1]) G S S^T
        Small inner = small_mul(t1, w1i);
        plus_identity(inner);
        Small f = small_mul(small_mul(w2i, inner), g);
        for (auto &row : f)
            row &= mask;
        // E = Winv[i-1] T[i] S S^T
        Small e = small_mul(w1i, t0);
        for (auto &row : e)
            row &= mask;
        // G[i+1] = (AV)^T(AV) S S^T + T[i]
        Small sq = squared;
        for (auto &row : sq)
            row &= mask;
        for (u32 i = 0; i < 64; ++i)
            g[i] = sq[i] ^ t0[i];
        // D = I + Winv[i] G[i+1]
        Small d = small_mul(w0i, g);
        plus_identity(d);

        SmallProduct dp, de, df, dd;
        dp.build(projected);
        de.build(e);
        df.build(f);
        dd.build(d);

        for (size_t r = 0; r < n; ++r) {
            x[r] ^= dp.apply(v0[r]);
            next[r] = (av0[r] & mask) ^ dd.apply(v0[r]) ^ de.apply(v1[r]) ^ df.apply(v2[r]);
        }
        v2.swap(v1);
        v1.swap(v0);
        v0.swap(next);

        forward(v0, image);
        backward(image, av0);
        Small new_t{}, new_sq{}, new_proj{};
        {
            Dot dt, ds, dpj;
            for (size_t r = 0; r < n; ++r) {
                dt.add(v0[r], av0[r]);
                ds.add(av0[r], av0[r]);
                dpj.add(v0[r], q[r]);
            }
            new_t = dt.m;
            new_sq = ds.m;
            new_proj = dpj.m;
        }
        w2i = w1i;
        w1i = w0i;
        t1 = t0;
        t0 = new_t;
        squared = new_sq;
        projection = new_proj;
    }

    res.iterations = iterations;

    // Кандидаты: дорожки x и последнего v0. Их образы M^T·vec лежат в
    // пространстве столбцов; зависимость образов даёт зависимость строк.
    std::vector<std::vector<u64>> cand_images;
    cand_images.reserve(128);
    {
        std::vector<u64> img(ncols, 0);
        for (auto *block : {&x, &v0}) {
            forward(*block, img);
            for (u32 lane = 0; lane < 64; ++lane) {
                std::vector<u64> packed(ncols_words, 0);
                for (size_t c = 0; c < ncols; ++c)
                    if ((img[c] >> lane) & 1)
                        packed[c / 64] |= 1ULL << (c % 64);
                cand_images.push_back(std::move(packed));
            }
        }
    }

    const auto combos = small_row_dependencies(cand_images, ncols);
    for (const auto &combo : combos) {
        if (res.deps.size() >= max_deps)
            break;
        std::vector<u64> vec(n, 0);
        for (u32 idx : combo) {
            const auto &src = (idx < 64) ? x : v0;
            const u32 lane = idx & 63;
            for (size_t r = 0; r < n; ++r)
                if ((src[r] >> lane) & 1)
                    vec[r] ^= 1ULL;
        }
        // проверяем M^T vec = 0
        std::vector<u64> check(ncols, 0);
        forward(vec, check);
        bool zero = true;
        for (size_t c = 0; c < ncols && zero; ++c)
            if (check[c])
                zero = false;
        if (!zero)
            continue;
        std::vector<u32> dep;
        for (size_t r = 0; r < n; ++r)
            if (vec[r])
                dep.push_back(orig[r]);
        if (dep.size() > 1)
            res.deps.push_back(std::move(dep));
    }
    if (res.deps.empty())
        return std::nullopt;
    return res;
}

} // namespace bignum::gnfs
