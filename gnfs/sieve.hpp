#pragma once

// ---------------------------------------------------------------------------
// gnfs/sieve.hpp — линейное решето GNFS по (a,b), 2 больших простых на сторону.
//
// Проход 1: байтовые логи обеих сторон (сколько бит нормы покрыто простыми
//           факторной базы) — это дешевле, чем пробное деление по всей базе.
// Проход 2: для «горячих» позиций (логи выше порога) собирается точный список
//           делящих простых базы; делятся только они, а остаток проверяется
//           на 1..2 больших простых.
//
// Нормы считаются в фиксированной ширине: рациональная |a - b*m| помещается в
// 128 бит, алгебраическая F(a,b) — в 256 бит при N <= ~400 бит. Это на два
// порядка дешевле, чем UInt<512> на каждую позицию.
// ---------------------------------------------------------------------------

#include "relation.hpp"

namespace bignum::gnfs {

// --- 256-битное беззнаковое с операциями «умножить на u64» и «разделить на
// --- u32»: ровно то, что нужно для F(a,b) и его кофактора. -----------------
struct U256
{
    u64 w[4]{0, 0, 0, 0};

    U256() = default;
    explicit U256(u64 v) { w[0] = v; }

    template <typename T>
    static U256 from_low(const T &v)
    {
        U256 r;
        constexpr u32 n = (T::WORDS < 4) ? T::WORDS : 4;
        for (u32 i = 0; i < n; ++i)
            r.w[i] = v.w[i];
        return r;
    }

    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }

    void mul_u64(u64 m)
    {
        unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            const unsigned __int128 cur = static_cast<unsigned __int128>(w[i]) * m + carry;
            w[i] = static_cast<u64>(cur);
            carry = cur >> 64;
        }
    }

    void add(const U256 &o)
    {
        unsigned __int128 carry = 0;
        for (int i = 0; i < 4; ++i) {
            const unsigned __int128 cur =
                static_cast<unsigned __int128>(w[i]) + o.w[i] + carry;
            w[i] = static_cast<u64>(cur);
            carry = cur >> 64;
        }
    }

    // Предполагается *this >= o.
    void sub(const U256 &o)
    {
        u64 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            const u64 a = w[i];
            const u64 b = o.w[i];
            const u64 d1 = a - b;
            const u64 b1 = (a < b) ? 1 : 0;
            const u64 d2 = d1 - borrow;
            const u64 b2 = (d1 < borrow) ? 1 : 0;
            w[i] = d2;
            borrow = b1 | b2;
        }
    }

    bool operator>=(const U256 &o) const
    {
        for (int i = 3; i >= 0; --i) {
            if (w[i] != o.w[i])
                return w[i] > o.w[i];
        }
        return true;
    }

    bool fits_u64() const { return (w[1] | w[2] | w[3]) == 0; }
    u64 low64() const { return w[0]; }

    u32 bit_width() const
    {
        for (int i = 3; i >= 0; --i)
            if (w[i] != 0)
                return static_cast<u32>(i) * 64 + static_cast<u32>(std::bit_width(w[i]));
        return 0;
    }

    void mul_small(u32 m)
    {
        u64 carry = 0;
        for (int i = 0; i < 4; ++i) {
            const unsigned __int128 cur =
                static_cast<unsigned __int128>(w[i]) * m + carry;
            w[i] = static_cast<u64>(cur);
            carry = static_cast<u64>(cur >> 64);
        }
    }

    // Деление на u32 на месте; возвращает остаток.
    u32 div_u32(u32 p)
    {
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            const unsigned __int128 cur = (static_cast<unsigned __int128>(rem) << 64) | w[i];
            w[i] = static_cast<u64>(cur / p);
            rem = static_cast<u64>(cur % p);
        }
        return static_cast<u32>(rem);
    }

    // Делит на p, только если p делит значение (иначе значение не меняется).
    bool try_div_u32(u32 p)
    {
        U256 q;
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            const unsigned __int128 cur = (static_cast<unsigned __int128>(rem) << 64) | w[i];
            q.w[i] = static_cast<u64>(cur / p);
            rem = static_cast<u64>(cur % p);
        }
        if (rem != 0)
            return false;
        *this = q;
        return true;
    }

    // Остаток по модулю u32 без изменения значения.
    u32 rem_u32(u32 p) const
    {
        u64 rem = 0;
        for (int i = 3; i >= 0; --i) {
            const unsigned __int128 cur = (static_cast<unsigned __int128>(rem) << 64) | w[i];
            rem = static_cast<u64>(cur % p);
        }
        return static_cast<u32>(rem);
    }
};

// Ключ дедупликации пары (a,b). 64-битный финализатор, а не упаковка
// (u32)a << 32 | b: при больших amul |a| выходит за 2^31, и усечение давало бы
// коллизии между разными парами.
inline u64 ab_key(i64 a, i64 b)
{
    u64 x = static_cast<u64>(a) * 0x9E3779B97F4A7C15ULL
            + static_cast<u64>(b) * 0xC2B2AE3D27D4EB4FULL;
    x ^= x >> 30;
    x *= 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 27;
    x *= 0x94D049BB133111EBULL;
    x ^= x >> 31;
    return x;
}

// --- специальное решето (special-q): целочисленная решётка ------------------
//
// Идеал (q, alpha - s) задаёт решётку L = {(a,b) : a = s*b (mod q)} с
// определителем q. Базис {(q,0),(s,1)} приводится по Гауссу к короткому
// базису (V1,V2); точки (a,b) = u*V1 + v*V2, и мы просеиваем прямоугольник в
// (u,v). Для каждого простого p факторной базы и его корня r условие
// p | F(a,b) (или p | a - b*m) линейно по (u,v): c1*u + c2*v = 0 (mod p).
struct SqBasis
{
    i64 a1 = 0, b1 = 0; // V1
    i64 a2 = 0, b2 = 0; // V2, |a1,b2 - a2,b1| = q
};

inline __int128 sq_norm2(i64 a, i64 b)
{
    return static_cast<__int128>(a) * a + static_cast<__int128>(b) * b;
}

// Приведение базиса решётки по Гауссу (Лагранжу).
inline void sq_gauss(i64 &a1, i64 &b1, i64 &a2, i64 &b2)
{
    for (int it = 0; it < 200; ++it) {
        if (sq_norm2(a1, b1) > sq_norm2(a2, b2)) {
            std::swap(a1, a2);
            std::swap(b1, b2);
        }
        const __int128 n1 = sq_norm2(a1, b1);
        if (n1 == 0)
            break;
        const __int128 dot = static_cast<__int128>(a1) * a2
                             + static_cast<__int128>(b1) * b2;
        i64 mu;
        if (dot >= 0)
            mu = static_cast<i64>((dot + n1 / 2) / n1);
        else
            mu = -static_cast<i64>((-dot + n1 / 2) / n1);
        if (mu == 0)
            break;
        a2 -= mu * a1;
        b2 -= mu * b1;
    }
}

inline SqBasis sq_reduce(u32 q, u32 s)
{
    i64 a1 = q, b1 = 0, a2 = s, b2 = 1;
    sq_gauss(a1, b1, a2, b2);
    return SqBasis{a1, b1, a2, b2};
}

// Перечислить все целочисленные точки решётки x*V1 + y*V2 в осях (u,v).
// Ограничивающий прямоугольник в (i,j) имеет площадь ~ площади области / |det|,
// поэтому для больших p перебор почти пустой (в отличие от сканирования строк).
template <typename F>
inline void sq_enum_lattice(i64 x1, i64 y1, i64 x2, i64 y2, i64 u_lo, i64 u_hi,
                            i64 v_lo, i64 v_hi, F &&mark)
{
    const i64 det = x1 * y2 - x2 * y1; // = +-p
    if (det == 0)
        return;
    const double idet = 1.0 / static_cast<double>(det);
    double imin = 1e18, imax = -1e18, jmin = 1e18, jmax = -1e18;
    const i64 us[2] = {u_lo, u_hi};
    const i64 vs[2] = {v_lo, v_hi};
    for (i64 u : us) {
        for (i64 v : vs) {
            const double i = (static_cast<double>(u) * y2
                              - static_cast<double>(v) * x2)
                             * idet;
            const double j = (-static_cast<double>(u) * y1
                              + static_cast<double>(v) * x1)
                             * idet;
            imin = std::min(imin, i);
            imax = std::max(imax, i);
            jmin = std::min(jmin, j);
            jmax = std::max(jmax, j);
        }
    }
    const i64 i0 = static_cast<i64>(std::floor(imin)) - 2;
    const i64 i1 = static_cast<i64>(std::ceil(imax)) + 2;
    const i64 j0 = static_cast<i64>(std::floor(jmin)) - 2;
    const i64 j1 = static_cast<i64>(std::ceil(jmax)) + 2;
    for (i64 i = i0; i <= i1; ++i) {
        const i64 ua = i * x1, va = i * y1;
        for (i64 j = j0; j <= j1; ++j) {
            const i64 u = ua + j * x2;
            const i64 v = va + j * y2;
            if (u >= u_lo && u <= u_hi && v >= v_lo && v <= v_hi)
                mark(u, v);
        }
    }
}

// Эталон для модульного теста (tests/test_sq_enum.cpp): базис решётки решений
// c1*u + c2*v = 0 (mod p), приведённый по Гауссу, и перебор по габаритному
// прямоугольнику в координатах решётки. В самом решете не используется.
inline bool sq_congruence_basis(u32 p, u32 c1, u32 c2, SqBasis &out)
{
    i64 x1, y1, x2, y2;
    if (c1 != 0) {
        const u32 inv = static_cast<u32>(inv_mod64(c1, p));
        const u32 k = static_cast<u32>((static_cast<u64>(p)
                                        - static_cast<u64>(c2) * inv % p)
                                       % p);
        // (p,0) и (k,1): определитель p, c1*k + c2 = 0 (mod p)
        x1 = p, y1 = 0, x2 = k, y2 = 1;
    } else if (c2 != 0) {
        // v = 0 (mod p), u произвольно
        x1 = 1, y1 = 0, x2 = 0, y2 = p;
    } else {
        return false; // p | q: вся решётка (возможно только при p = q)
    }
    sq_gauss(x1, y1, x2, y2);
    out = SqBasis{x1, y1, x2, y2};
    return true;
}

// --- перечисление конгруэнции целочисленными шагами -------------------------
//
// Условие p | F(a,b) (или p | a - b*m) линейно по (u,v): c1*u + c2*v = 0 (mod p).
// Нужны все точки решётки в прямоугольнике (u,v) — и как можно дешевле: при
// maxbox = 2^21 на один q приходится ~90 тыс. элементов ФБ и ~5 млн точек, а
// соотношений из них получается единицы. Поэтому никаких double и никаких
// делений в цикле: деления только при построении (3-5 на элемент ФБ за q) и
// при инициализации границ (6 на элемент на чанк).
//
// Случаи:
//   * c1 == 0 (g1 = gcd(c1, m) = m): v = 0 (mod m/gcd(c2,m)) — целые строки;
//   * c2 == 0 при обратимом c1: u = 0 (mod m) — целые столбцы (udir);
//   * m <  Du: в строке несколько точек, идём по строке шагом m (только сложения);
//   * m >= Du и gcd(c1,m) == 1, gcd(k,m) == 1: в строке не больше одной точки.
//     Базис решётки u = k*v (mod m) с |x| < Du строится частичным Евклидом от
//     векторов (m,0) и (k-m,1); из двух кандидатов берётся вектор с меньшим y
//     (Франке—Клейнжунг). Перечисление идёт по столбцам i: для каждого столбца
//     границы j обновляются инкрементально (пол последовательности
//     floor((C - i*S)/D)), внутри столбца точки идут шагом базисного вектора —
//     одни сложения;
//   * gcd(c1,m) == 1, но gcd(k,m) > 1: цепочка упирается в (0, m/gcd(k,m)) —
//     столбцовый вектор (xp,yp) с |xp| = gcd(k,m), внутри столбца шаг по v;
//   * gcd(c1,m) > 1 (степени простых в ФБ): обратного к c1 нет, сравнение
//     решается по строкам как c1*u = -c2*v (mod m) — активные строки с шагом
//     m/gcd(c2,g), на строке шаг по u равен m/g (g = gcd(c1,m)).

// Последовательность floor((C - i*S)/D) при D > 0: хранит (q, r) с
// N = q*D + r, 0 <= r < D, и шаг S = dq*D + dr. Шаг — только сложения.
struct SqFloor
{
    i64 q = 0, r = 0;   // текущее floor(N/D) и N mod D
    i64 dq = 0, dr = 0; // разложение шага S по модулю D
    u32 d = 1;
    double inv_d = 1.0; // 1/d для fdiv_inv (общий на пару последовательностей)

    static i64 fdiv_inv(i64 a, i64 b, double inv)
    {
        // b > 0. Приблизительное частное через double (a и b укладываются в
        // 53 бита) и точная доводка остатка.
        if (a >= (i64(1) << 53) || a <= -(i64(1) << 53)) {
            i64 q = a / b;
            if (a - q * b < 0)
                --q;
            return q;
        }
        i64 q = static_cast<i64>(static_cast<double>(a) * inv);
        i64 r = a - q * b;
        while (r < 0) {
            --q;
            r += b;
        }
        while (r >= b) {
            ++q;
            r -= b;
        }
        return q;
    }
    static i64 fdiv(i64 a, i64 b)
    {
        return fdiv_inv(a, b, 1.0 / static_cast<double>(b));
    }
    void slope(i64 s, u32 dd)
    {
        d = dd;
        const i64 qs = fdiv(s, static_cast<i64>(dd));
        dq = qs;
        dr = s - qs * static_cast<i64>(dd);
    }
    // Задать уже разложенный наклон (считается один раз на q, не на тайл).
    void set_slope(i64 dq_, i64 dr_, u32 d_)
    {
        dq = dq_;
        dr = dr_;
        d = d_;
        inv_d = 1.0 / static_cast<double>(d_);
    }
    void set_slope_inv(i64 dq_, i64 dr_, u32 d_, double inv)
    {
        dq = dq_;
        dr = dr_;
        d = d_;
        inv_d = inv;
    }
    void value(i64 c)
    {
        q = fdiv_inv(c, static_cast<i64>(d), inv_d);
        r = c - q * static_cast<i64>(d);
    }
    void next()
    {
        r -= dr;
        q -= dq;
        // r после вычитания лежит в (-d, d), поэтому достаточно одной
        // поправки; ветку заменяем арифметическим сдвигом.
        const i64 mask = r >> 63;
        r += static_cast<i64>(d) & mask;
        q += mask;
    }
};

// Готовая конгруэнция (считается один раз на (q, элемент ФБ) и переиспользуется
// всеми чанками и вторым проходом).
struct SqCong
{
    i64 k = 0;          // u = k*v (mod p) для случая A
    i64 x1 = 0, y1 = 0; // базис: B1 — столбцевой вектор, B2 — шаг внутри столбца
    i64 x2 = 0, y2 = 0; // |det| = m; при x2 == 0 вырожденный базис (столбцы по u)
    u32 p = 0;          // модуль (для pp_* — после сокращения, см. sq_make_cong)
    bool ok = false;    // false: решётка не определена (p | q)
    bool udir = false;  // c2 == 0: u = 0 (mod p)
    // Общий случай (модуль составной, gcd(c1,m) > 1): решение существует только
    // на строках v = v0 (mod t), и на такой строке u = u0 (mod s), где s*m' = m.
    bool gdir = false;
    i64 gs = 0;   // шаг по u внутри активной строки
    i64 gt = 0;   // шаг по v между активными строками
    i64 gu0 = 0;  // начальное u-смещение (0 <= gu0 < gs) для первой активной строки
    i64 gdu = 0;  // приращение смещения при переходе к следующей активной строке
};

inline SqCong sq_make_cong(u32 p, u32 c1, u32 c2, i64 du, i64 dv,
                            bool centered = false);

// Быстрый обратный по простому модулю p (0 < a < p): 32-битные деления
// в расширенном Евклиде вместо 64-битных. Коэффициенты Безу помещаются в i64.
inline u32 inv_mod_prime_u32(u32 a, u32 m)
{
    u32 r = m, nr = a;
    i64 t = 0, nt = 1;
    while (nr != 0) {
        const u32 q = r / nr;
        const u32 rr = r - q * nr;
        r = nr;
        nr = rr;
        const i64 tt = t - static_cast<i64>(q) * nt;
        t = nt;
        nt = tt;
    }
    if (t < 0)
        t += static_cast<i64>(m);
    return static_cast<u32>(t);
}

// Дополнить конгруэнцию по уже вычисленному k = -c2/c1 (mod m).
// Для m < du достаточно случая A (u = k*v mod m): базис решётки и наклоны
// при этом не нужны, что экономит частичный Евклид на малых простых.
inline void sq_finish_cong_from_k(SqCong &c, u32 m, u32 k, i64 du, i64 dv,
                                  bool centered = false)
{
    c.k = k;
    c.ok = true;
    if (k == 0) {
        c.udir = true;
        return;
    }
    if (static_cast<i64>(m) < du)
        return;
    // Частичный Евклид: векторы решётки с убывающим |x|; останавливаемся на
    // первом, у которого |x| < du. Он и есть вектор с минимальным y.
    const i64 W = du;
    i64 xp = static_cast<i64>(m), yp = 0, xc = static_cast<i64>(k) - static_cast<i64>(m),
        yc = 1;
    auto mag = [](i64 v) -> u64 { return v < 0 ? static_cast<u64>(-v) : static_cast<u64>(v); };
    int guard = 0;
    while (xc != 0 && (xc < 0 ? -xc : xc) >= W && guard++ < 200) {
        const u32 axp = static_cast<u32>(mag(xp));
        const u32 axc = static_cast<u32>(mag(xc));
        i64 q = static_cast<i64>(axp / axc);
        if (q < 1)
            q = 1;
        const i64 xd = xp + q * xc, yd = yp + q * yc;
        xp = xc;
        yp = yc;
        xc = xd;
        yc = yd;
    }
    if (xc == 0) {
        // Цепочка упёрлась в (0, m/|xp|): это значит, что gcd(k, m) = |xp| и
        // решётка содержит вертикальный вектор. Тогда по u шаг |xp| (столбцов
        // du/|xp|), а внутри столбца — шаг по v. Базис (xp,yp),(0,m/|xp|).
        const i64 g = (xp < 0 ? -xp : xp);
        if (g == 0 || static_cast<i64>(m) % g != 0) {
            c.ok = false;
            return;
        }
        c.x1 = xp;
        c.y1 = yp;
        c.x2 = 0;
        c.y2 = static_cast<i64>(m) / g;
        return;
    }
    const i64 ax = xc, ay = yc;
    // Второй носитель: минимальное y из «следующего в цепочке» и
    // полуконвергента, впервые попадающего в |x| < du.
    const u32 axp = static_cast<u32>(mag(xp));
    const u32 axc = static_cast<u32>(mag(xc));
    i64 q1 = static_cast<i64>(axp / axc);
    if (q1 < 1)
        q1 = 1;
    const i64 b1x = xp + q1 * xc, b1y = yp + q1 * yc;
    const u32 m0u = (axp > static_cast<u32>(W) ? axp - static_cast<u32>(W) : 0u) / axc + 1u;
    i64 m0 = static_cast<i64>(m0u);
    if (m0 < 1)
        m0 = 1;
    const i64 b2x = xp + m0 * xc, b2y = yp + m0 * yc;
    const bool use2 = (b2y <= b1y);
    const i64 bx = use2 ? b2x : b1x, by = use2 ? b2y : b1y;
    const auto iabs = [](i64 v) { return v < 0 ? -v : v; };
    if (iabs(ax) >= W || iabs(bx) >= W || ax * by - bx * ay == 0) {
        c.ok = false;
        return;
    }
    // Внутренним (шаг внутри столбца) делаем вектор с меньшим охватом по
    // ширине диапазона столбцов: (du*|y| + dv*|x|)/p.
    if (du * iabs(ay) + dv * iabs(ax) >= du * iabs(by) + dv * iabs(bx)) {
        c.x1 = bx;
        c.y1 = by;
        c.x2 = ax;
        c.y2 = ay;
    } else {
        c.x1 = ax;
        c.y1 = ay;
        c.x2 = bx;
        c.y2 = by;
    }
    if (c.y2 == 0) {
        c.ok = false;
        return;
    }
    // Быстрое отсечение пустых попаданий для центрированного прямоугольника
    // [-U,U]x[-V,V] (так устроена область special-q): если ни один базисный
    // вектор и ни одна ближайшая их комбинация не лежит в области, точек в ней
    // нет — не считаем наклоны и не запускаем sq_enum_cong.
    if (centered) {
        const i64 U = (du - 1) / 2;
        const i64 V = (dv - 1) / 2;
        auto fits = [&](i64 i, i64 j) {
            const __int128 u = static_cast<__int128>(i) * c.x1
                               + static_cast<__int128>(j) * c.x2;
            const __int128 v = static_cast<__int128>(i) * c.y1
                               + static_cast<__int128>(j) * c.y2;
            return u >= -U && u <= U && v >= -V && v <= V;
        };
        if (!fits(1, 0) && !fits(0, 1) && !fits(1, 1) && !fits(1, -1)) {
            c.ok = false;
            return;
        }
    }
    // Наклоны границ j (u_s/u_d/u_dq/u_dr и v_*) теперь считаются в
    // sq_enum_cong только для непустых конгруэнций: для пустых (i_lo > i_hi)
    // и одно-столбцовых они не нужны.
}

// Конгруэнция по простому модулю p (rat/alg факторная база): gcd(c1,p)==1,
// отдельный быстрый путь без gcd и с 32-битным обратным.
inline SqCong sq_make_cong_prime(u32 p, u32 c1, u32 c2, i64 du, i64 dv,
                                 bool centered = false)
{
    SqCong c;
    c.p = p;
    if (c1 == 0 && c2 == 0)
        return c;
    if (c1 == 0) {
        // v = 0 (mod p): редкий случай, общий путь с gdir.
        return sq_make_cong(p, c1, c2, du, dv, centered);
    }
    const u32 inv = inv_mod_prime_u32(c1, p);
    const u32 k = static_cast<u32>((static_cast<u64>(p)
                                    - static_cast<u64>(c2) * inv % p)
                                   % p);
    sq_finish_cong_from_k(c, p, k, du, dv, centered);
    return c;
}

// Построение конгруэнции c1*u + c2*v = 0 (mod p) для области Du x Dv.
// Модуль может быть составным (элементы pp_* — степени простых). Тогда
// g = gcd(c1, mod) > 1 и обратного к c1 по модулю нет: решаем сравнение как
// c1*u = -c2*v (mod m) — по строкам. Оно разрешимо по u только при
// g | c2*v, то есть на строках v = v0 (mod m/gcd(c2,g)); на такой строке
// u = u0 (mod s), s = m/g. Делим только при построении (на q, а не на точку).
inline SqCong sq_make_cong(u32 p, u32 c1, u32 c2, i64 du, i64 dv, bool centered)
{
    SqCong c;
    c.p = p;
    if (c1 == 0 && c2 == 0)
        return c; // p | q: решётка не определена (недостижимо: q > bound_alg)
    const u32 g1 = std::gcd(c1, p);
    if (g1 != 1) {
        // --- общий случай: составной модуль или c1 == 0 ---
        const u32 s = p / g1;            // шаг по u
        const u32 d = std::gcd(c2, g1);  // g1 | c2*v  <=>  (g1/d) | v
        const u32 t = g1 / d;            // шаг по v между активными строками
        // u = -inv(c1/g1) * (c2*v/g1) (mod s); при v -> v+t аргумент растёт на c2/d
        const u64 inv = (s > 1) ? inv_mod64(c1 / g1, s) : 0;
        c.ok = true;
        c.gdir = true;
        c.gs = static_cast<i64>(s);
        c.gt = static_cast<i64>(t);
        if (s == 1)
            return c; // целые строки: u любое (g1 == m, c2*v == 0 (mod m))
        const i64 step_v = static_cast<i64>(static_cast<u64>(c2) / d); // c2/d
        // смещение для первой активной строки: k0 = r0/t, r0 — первое v = 0 (mod t)
        const i64 k0 = 0; // r0 = 0
        i64 u0 = -(k0 * step_v % static_cast<i64>(s)) * static_cast<i64>(inv);
        u0 %= static_cast<i64>(s);
        if (u0 < 0)
            u0 += static_cast<i64>(s);
        c.gu0 = u0;
        i64 du_st = -(step_v % static_cast<i64>(s)) * static_cast<i64>(inv);
        du_st %= static_cast<i64>(s);
        if (du_st < 0)
            du_st += static_cast<i64>(s);
        c.gdu = du_st;
        return c;
    }
    const u32 m = p;
    // k = -c2 / c1 (mod m): расширенный Евклид на (m, c1)
    i64 t = 0, nt = 1, r = static_cast<i64>(m), nr = static_cast<i64>(c1 % m);
    while (nr != 0) {
        const i64 q = r / nr;
        const i64 tt = t - q * nt;
        t = nt;
        nt = tt;
        const i64 rr = r - q * nr;
        r = nr;
        nr = rr;
    }
    if (r != 1)
        return c; // недостижимо: gcd(c1,m) == 1
    if (t < 0)
        t += m;
    const u32 k = static_cast<u32>((static_cast<u64>(m)
                                    - static_cast<u64>(c2) * static_cast<u32>(t) % m)
                                   % m);
    sq_finish_cong_from_k(c, m, k, du, dv, centered);
    return c;
}

// Перечислить точки конгруэнции в прямоугольнике [u_lo,u_hi] x [v_lo,v_hi].
template <typename F>
inline void sq_enum_cong(const SqCong &c, i64 u_lo, i64 u_hi, i64 v_lo, i64 v_hi, F &&mark)
{
    if (!c.ok)
        return;
    const i64 p = static_cast<i64>(c.p);
    const i64 du = u_hi - u_lo + 1;
    if (c.gdir) {
        // Общий случай: активные строки v = 0 (mod gt), на строке u = u0 (mod gs).
        const i64 s = c.gs, t = c.gt;
        i64 va = v_lo;
        if (t > 1) {
            const i64 rr = ((va % t) + t) % t;
            if (rr != 0)
                va += t - rr;
        }
        if (s == 1) { // целые строки
            for (i64 v = va; v <= v_hi; v += t)
                for (i64 u = u_lo; u <= u_hi; ++u)
                    mark(u, v);
            return;
        }
        // смещение первой активной строки чанка: одно деление на чанк
        i64 off = c.gu0 + (va / t) * c.gdu;
        off %= s;
        if (off < 0)
            off += s;
        i64 u = u_lo + (((off - u_lo) % s + s) % s);
        for (i64 v = va; v <= v_hi; v += t) {
            for (i64 uu = u; uu <= u_hi; uu += s)
                mark(uu, v);
            u += c.gdu;
            if (u >= u_lo + s)
                u -= s;
        }
        return;
    }
    if (c.udir) { // целые столбцы
        for (i64 u = u_lo + ((-u_lo) % p + p) % p; u <= u_hi; u += p)
            for (i64 v = v_lo; v <= v_hi; ++v)
                mark(u, v);
        return;
    }
    if (p < du) {
        // Случай A: в строке ceil(du/p) точек; идём по строке шагом p.
        i64 u0 = ((c.k * ((v_lo % p + p) % p)) % p - u_lo) % p;
        if (u0 < 0)
            u0 += p;
        for (i64 v = v_lo; v <= v_hi; ++v) {
            for (i64 u = u_lo + u0; u <= u_hi; u += p)
                mark(u, v);
            u0 += c.k;
            if (u0 >= p)
                u0 -= p;
        }
        return;
    }
    if (c.x2 == 0) {
        // Вырожденный базис: u = i*x1 (шаг по u), внутри — шаг по v на y2.
        const i64 ax = c.x1, ay = c.y1, by = c.y2; // |ax*by| = p
        i64 i_lo, i_hi;
        if (ax > 0) {
            i_lo = SqFloor::fdiv(u_lo + ax - 1, ax);
            i_hi = SqFloor::fdiv(u_hi, ax);
        } else {
            const i64 A = -ax;
            i_lo = -SqFloor::fdiv(u_hi, A);
            i_hi = -SqFloor::fdiv(u_lo + A - 1, A);
        }
        for (i64 i = i_lo; i <= i_hi; ++i) {
            const i64 u = i * ax;
            if (u < u_lo || u > u_hi)
                continue;
            const i64 base = i * ay;
            const i64 j_lo = SqFloor::fdiv(v_lo - base + by - 1, by);
            const i64 j_hi = SqFloor::fdiv(v_hi - base, by);
            for (i64 j = j_lo; j <= j_hi; ++j)
                mark(u, base + j * by);
        }
        return;
    }
    // Случай B: в строке ровно одна точка, перебираем по столбцам базиса.
    // Границы j берём сразу по обоим ограничениям — по u и по v: иначе на
    // узкой полосе v (L1-тайл) перебор шёл бы по всем j из ширины u и почти
    // всё отбрасывал. Обе пары границ — последовательности floor((C-i*S)/D);
    // наклоны S/D раскладываются здесь только для непустых конгруэнций,
    // внутри цикла по i — только сложения.
    const i64 cx = c.x1, cy = c.y1, vx = c.x2, vy = c.y2;
    const i64 det = cx * vy - vx * cy; // = ±p
    const i64 D = (det < 0 ? -det : det);
    // Диапазон i: i = (u*vy - v*vx)/det по углам области.
    i64 nmin = u_lo * vy - v_lo * vx, nmax = nmin;
    {
        const i64 corners[3] = {u_lo * vy - v_hi * vx, u_hi * vy - v_lo * vx,
                                u_hi * vy - v_hi * vx};
        for (i64 x : corners) {
            nmin = std::min(nmin, x);
            nmax = std::max(nmax, x);
        }
    }
    const double inv_D = 1.0 / static_cast<double>(D);
    const i64 flo = SqFloor::fdiv_inv(nmin, D, inv_D), fhi = SqFloor::fdiv_inv(nmax, D, inv_D);
    const i64 nlo = (nmin - flo * D != 0) ? flo + 1 : flo; // ceil(nmin/D)
    const i64 i_lo = (det > 0) ? nlo : -fhi;
    const i64 i_hi = (det > 0) ? fhi : -nlo;
    if (i_lo > i_hi)
        return;

    const i64 u_s = (vx > 0) ? cx : -cx;
    const i64 v_s = (vy > 0) ? cy : -cy;
    const u32 ud = std::max<u32>(1, static_cast<u32>(vx > 0 ? vx : -vx));
    const u32 vd = std::max<u32>(1, static_cast<u32>(vy > 0 ? vy : -vy));
    const double inv_ud = 1.0 / static_cast<double>(ud);
    const double inv_vd = 1.0 / static_cast<double>(vd);
    const i64 u_lo_j = (vx > 0) ? u_lo : -u_hi;
    const i64 u_hi_j = (vx > 0) ? u_hi : -u_lo;
    const i64 v_lo_j = (vy > 0) ? v_lo : -v_hi;
    const i64 v_hi_j = (vy > 0) ? v_hi : -v_lo;
    if (i_lo == i_hi) {
        // Один столбец: не заводим 4 SqFloor и не крутим next(); считаем
        // границы j напрямую парой делений.
        const i64 i = i_lo;
        const i64 udl = static_cast<i64>(ud);
        const i64 vdl = static_cast<i64>(vd);
        const i64 j_lo = std::max(
            SqFloor::fdiv_inv(u_lo_j + udl - 1 - i * u_s, udl, inv_ud),
            SqFloor::fdiv_inv(v_lo_j + vdl - 1 - i * v_s, vdl, inv_vd));
        const i64 j_hi = std::min(
            SqFloor::fdiv_inv(u_hi_j - i * u_s, udl, inv_ud),
            SqFloor::fdiv_inv(v_hi_j - i * v_s, vdl, inv_vd));
        if (j_lo <= j_hi) {
            i64 u = i * cx + j_lo * vx, v = i * cy + j_lo * vy;
            for (i64 j = j_lo; j <= j_hi; ++j) {
                mark(u, v);
                u += vx;
                v += vy;
            }
        }
        return;
    }
    const i64 udq = SqFloor::fdiv_inv(u_s, static_cast<i64>(ud), inv_ud);
    const i64 vdq = SqFloor::fdiv_inv(v_s, static_cast<i64>(vd), inv_vd);
    const i64 udr = u_s - udq * static_cast<i64>(ud);
    const i64 vdr = v_s - vdq * static_cast<i64>(vd);
    SqFloor ulo_f, uhi_f, vlo_f, vhi_f;
    ulo_f.set_slope_inv(udq, udr, ud, inv_ud);
    uhi_f.set_slope_inv(udq, udr, ud, inv_ud);
    vlo_f.set_slope_inv(vdq, vdr, vd, inv_vd);
    vhi_f.set_slope_inv(vdq, vdr, vd, inv_vd);
    ulo_f.value(u_lo_j + static_cast<i64>(ud) - 1 - i_lo * u_s);
    uhi_f.value(u_hi_j - i_lo * u_s);
    vlo_f.value(v_lo_j + static_cast<i64>(vd) - 1 - i_lo * v_s);
    vhi_f.value(v_hi_j - i_lo * v_s);
    for (i64 i = i_lo; i <= i_hi; ++i) {
        const i64 j_lo = std::max(ulo_f.q, vlo_f.q);
        const i64 j_hi = std::min(uhi_f.q, vhi_f.q);
        if (j_lo <= j_hi) {
            i64 u = i * cx + j_lo * vx, v = i * cy + j_lo * vy;
            for (i64 j = j_lo; j <= j_hi; ++j) {
                mark(u, v);
                u += vx;
                v += vy;
            }
        }
        ulo_f.next();
        uhi_f.next();
        vlo_f.next();
        vhi_f.next();
    }
}

// Построчное перечисление конгруэнции для малых простых (p < 2^15).
// Если gcd(c1, p) == 1, все решения — u = k*v (mod p); смещение off =
// (k*v - u_lo) mod p переносится между L1-тайлами, поэтому на тайл не
// приходится ни одного деления и ни одной инициализации SqFloor: только
// сложения и сравнения. Для p >= Du в строке не больше одной точки.
inline i64 sq_row_offset(const SqCong &c, i64 u_lo, i64 v_lo)
{
    if (!c.ok || c.gdir)
        return 0;
    const i64 p = static_cast<i64>(c.p);
    auto modp = [p](i64 x) {
        i64 r = x % p;
        if (r < 0)
            r += p;
        return r;
    };
    const i64 vm = modp(v_lo);
    const i64 um = modp(u_lo);
    i64 off = (c.k * vm) % p;
    off = modp(off - um);
    return off;
}

template <typename F>
inline void sq_enum_rows(const SqCong &c, i64 u_lo, i64 u_hi, i64 v_lo, i64 v_hi,
                         i64 &off, F &&mark)
{
    if (!c.ok || c.gdir)
        return;
    const i64 p = static_cast<i64>(c.p);
    const i64 k = c.k;
    const i64 du = u_hi - u_lo + 1;
    if (p >= du) {
        for (i64 v = v_lo; v <= v_hi; ++v) {
            if (off < du)
                mark(u_lo + off, v);
            off += k;
            if (off >= p)
                off -= p;
        }
    } else {
        for (i64 v = v_lo; v <= v_hi; ++v) {
            for (i64 u = u_lo + off; u <= u_hi; u += p)
                mark(u, v);
            off += k;
            if (off >= p)
                off -= p;
        }
    }
}

// Быстрое добавление логов малого простого в массив тайла построчным шагом.
// Для p >= du попадание не чаще одного на строку; чтобы не было
// непредсказуемой ветки на каждой строке, промах пишет в фиктивную ячейку
// dummy в конце массива (она не читается). Для p < du в строке несколько
// точек с шагом p — цикл по строке идёт только по попаданиям.
template <typename V>
inline void sq_enum_rows_add(const SqCong &c, i64 &off, i64 u_lo, i64 du, i64 rows,
                             u16 lp, V &arr, size_t dummy)
{
    const i64 p = static_cast<i64>(c.p);
    const i64 k = c.k;
    const size_t du_sz = static_cast<size_t>(du);
    size_t base = 0;
    if (p >= du) {
        for (i64 r = 0; r < rows; ++r, base += du_sz) {
            const size_t idx =
                (off < du) ? base + static_cast<size_t>(off) : dummy;
            arr[idx] = static_cast<u16>(arr[idx] + lp);
            off += k;
            if (off >= p)
                off -= p;
        }
    } else {
        const size_t step = static_cast<size_t>(p);
        for (i64 r = 0; r < rows; ++r, base += du_sz) {
            const size_t end = base + du_sz;
            for (size_t idx = base + static_cast<size_t>(off); idx < end; idx += step)
                arr[idx] = static_cast<u16>(arr[idx] + lp);
            off += k;
            if (off >= p)
                off -= p;
        }
    }
}
// Простые в [lo,hi] сегментированным решетом (для диапазона special-q).
inline std::vector<u32> sq_primes(u32 lo, u32 hi)
{
    std::vector<u32> out;
    if (hi < lo || lo < 2)
        lo = 2;
    const u32 seg = 1u << 18;
    std::vector<u32> base = ::u128::utils::primes(static_cast<unsigned>(
        std::min<u64>(65536, static_cast<u64>(std::sqrt(static_cast<double>(hi))) + 2)));
    std::vector<u8> mark;
    for (u64 s0 = lo; s0 <= hi; s0 += seg) {
        const u64 s1 = std::min<u64>(static_cast<u64>(hi), s0 + seg - 1);
        const u32 len = static_cast<u32>(s1 - s0 + 1);
        mark.assign(len, 1);
        for (u32 p : base) {
            if (static_cast<u64>(p) * p > s1)
                break;
            u64 st = std::max<u64>(static_cast<u64>(p) * p,
                                   ((s0 + p - 1) / p) * static_cast<u64>(p));
            for (u64 x = st; x <= s1; x += p)
                mark[static_cast<u32>(x - s0)] = 0;
        }
        for (u32 k = 0; k < len; ++k) {
            const u64 x = s0 + k;
            if (mark[k] && x >= 2)
                out.push_back(static_cast<u32>(x));
        }
    }
    return out;
}

// Настройки special-q (переопределяются переменными окружения для замеров).
struct SqCfg
{
    // Допустимое число больших простых в остатке (кроме q): значение из
    // GNFS_SQ_ALP / GNFS_SQ_RLP. Если GNFS_SQ_RLP не задан явно, для N
    // разрядностью >= 240 бит включается rlp=1 (ALP остаётся 0), а для
    // 210..239 бит — rlp=0 (см. ТЗ этапа 10: на полном прогоне парадокс дней
    // рождения обеспечивает склейку через графовый фильтр, на маленьком окне
    // одиночного 1-RLP не хватало пар).
    int alp = 0;
    int rlp = 0;
    bool rlp_explicit = false;
    i64 amul = 128; // во сколько раз область special-q шире линейного решета
    // Предел числа ячеек (u,v) на поток. 0 — взять GnfsParams::maxbox
    // (он задаётся в choose_params); ненулевое — принудительно из
    // GNFS_SQ_MAXBOX для замеров.
    i64 maxbox = 0;
};

// Ячеек (u,v) в одном L1-тайле special-q: 32768 * 2 байта = 64 КБ на массив
// логов. Большие простые (p >= 2^15) перечисляются один раз на весь
// прямоугольник и раскладываются в бакеты этих тайлов; внутренний цикл решета
// идёт по тайлам, удерживая ratv/algv в L1d. GNFS_SQ_CELLS переопределяет
// размер тайла для замеров.
inline i64 sq_tile_cells()
{
    static const i64 v = []() -> i64 {
        if (const char *s = std::getenv("GNFS_SQ_CELLS"))
            return static_cast<i64>(std::strtoll(s, nullptr, 10));
        return static_cast<i64>(1) << 15;
    }();
    return v;
}

inline const SqCfg &sq_cfg()
{
    static const SqCfg c = [] {
        SqCfg c;
        if (const char *s = std::getenv("GNFS_SQ_ALP"))
            c.alp = std::atoi(s);
        if (const char *s = std::getenv("GNFS_SQ_RLP")) {
            c.rlp = std::atoi(s);
            c.rlp_explicit = true;
        }
        if (const char *s = std::getenv("GNFS_SQ_AMUL"))
            c.amul = std::strtoll(s, nullptr, 10);
        if (const char *s = std::getenv("GNFS_SQ_MAXBOX"))
            c.maxbox = std::strtoll(s, nullptr, 10);
        return c;
    }();
    return c;
}

// Автоматический порог RLP: явное GNFS_SQ_RLP всегда важнее; без него 1-LP
// по рациональной стороне включается только на больших числах (>= 240 бит),
// где объём сырых строк уже позволяет графовому фильтру склеивать пары.
inline int sq_effective_alp(const SqCfg &cfg, u32 bits)
{
    (void)bits;
    return cfg.alp;
}

inline int sq_effective_rlp(const SqCfg &cfg, u32 bits)
{
    if (cfg.rlp_explicit)
        return cfg.rlp;
    return bits >= 240 ? 1 : 0;
}

// Остаток x mod p по заранее посчитанной 1.0/p (double). Для |x| < 2^52
// x и произведение x/p представимы в double без потери точности, поэтому
// частное отличается от точного не более чем на единицу и доводится
// поправками; это заменяет медленное 64-битное целочисленное деление.
inline u32 sq_mod_inv(i64 x, u32 p, double invp)
{
    constexpr i64 kLimit = i64(1) << 52;
    if (x > -kLimit && x < kLimit) {
        i64 q = static_cast<i64>(static_cast<double>(x) * invp);
        i64 r = x - q * static_cast<i64>(p);
        if (r < 0) {
            r += p;
            if (r < 0)
                r += p;
        } else if (r >= static_cast<i64>(p)) {
            r -= p;
            if (r >= static_cast<i64>(p))
                r -= p;
        }
        return static_cast<u32>(r);
    }
    i64 m = x % static_cast<i64>(p);
    if (m < 0)
        m += p;
    return static_cast<u32>(m);
}

template <typename T>
class GnfsSieve
{
public:
    GnfsSieve(const T &n, const PolyModel<T> &model, const GnfsParams &params,
              const FactorBase &fb)
        : m_n(n), m_model(model), m_params(params), m_fb(fb), m_d(model.d),
          m_bits(n.bit_width())
    {
        m_neg_coeffs = model.neg;
        if (m_neg_coeffs.size() != model.coeffs.size())
            m_neg_coeffs.assign(model.coeffs.size(), false);
        m_ld_coeffs.resize(model.coeffs.size());
        for (size_t i = 0; i < model.coeffs.size(); ++i) {
            long double v = to_long_double_u(model.coeffs[i]);
            if (m_neg_coeffs[i])
                v = -v;
            m_ld_coeffs[i] = v;
        }
        m_ld_m = to_long_double_u(model.m);
        m_log2_m = std::log2(static_cast<double>(m_ld_m));

        m_rat_m_mod.resize(fb.rat.size());
        for (size_t i = 0; i < fb.rat.size(); ++i)
            m_rat_m_mod[i] = static_cast<u32>(::bignum::ops::rem_u32(model.m, fb.rat[i].p));

        // m mod p^k для степеней малых простых (решето добавляет log2(p) за
        // каждую копию p в норме, см. FbPower).
        m_pp_rat_mod.resize(fb.pp_rat.size());
        for (size_t i = 0; i < fb.pp_rat.size(); ++i)
            m_pp_rat_mod[i] =
                static_cast<u32>(::bignum::ops::rem_u32(model.m, fb.pp_rat[i].mod));

        // Обратные 1/p для быстрого приведения (double) в special-q: простые
        // ФБ фиксированы на всё окно q, поэтому считаем их один раз.
        m_inv_rat.resize(fb.rat.size());
        for (size_t i = 0; i < fb.rat.size(); ++i)
            m_inv_rat[i] = 1.0 / static_cast<double>(fb.rat[i].p);
        m_inv_alg.resize(fb.alg.size());
        for (size_t i = 0; i < fb.alg.size(); ++i)
            m_inv_alg[i] = 1.0 / static_cast<double>(fb.alg[i].p);
        m_inv_pp_rat.resize(fb.pp_rat.size());
        for (size_t i = 0; i < fb.pp_rat.size(); ++i)
            m_inv_pp_rat[i] = 1.0 / static_cast<double>(fb.pp_rat[i].mod);
        m_inv_pp_alg.resize(fb.pp_alg.size());
        for (size_t i = 0; i < fb.pp_alg.size(); ++i)
            m_inv_pp_alg[i] = 1.0 / static_cast<double>(fb.pp_alg[i].mod);

        m_coeff_u256.resize(model.coeffs.size());
        for (size_t i = 0; i < model.coeffs.size(); ++i)
            m_coeff_u256[i] = U256::from_low(model.coeffs[i]);

        m_m_u128_fits = model.m.bit_width() <= 118;
        m_m_u128 =
            m_m_u128_fits
                ? ((static_cast<unsigned __int128>(model.m.word(1)) << 64)
                   | static_cast<unsigned __int128>(model.m.word(0)))
                : 0;
        m_m_shift = model.m.bit_width();
        m_lp_rat2 = static_cast<u64>(params.lp_rat) * params.lp_rat;
        m_lp_alg2 = static_cast<u64>(params.lp_alg) * params.lp_alg;
        m_rat_bound = params.bound_rat;
        m_alg_bound = params.bound_alg;
        m_a_bits = static_cast<u32>(std::bit_width(params.sieve_A));
    }

    std::vector<Relation> run(size_t target_rows, u32 max_b,
                              std::function<void(const std::string &)> status_cb,
                              u32 start_b = 1)
    {
        m_target = target_rows;
        m_max_b = max_b;
        m_b_counter.store(start_b);
        m_status_cb = status_cb;
        m_start = std::chrono::steady_clock::now();
        m_last_status = m_start;
        m_done.store(false);

        const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());
        std::vector<std::thread> workers;
        workers.reserve(nthreads);
        for (u32 t = 0; t < nthreads; ++t) {
            workers.emplace_back([this, t]() {
                ::bignum::cpu::pin_current_thread(t);
                worker();
            });
        }
        for (auto &w : workers)
            if (w.joinable())
                w.join();

        std::lock_guard<std::mutex> lock(m_mutex);
        std::vector<Relation> out;
        out.swap(m_relations);
        return out;
    }

    // --- специальное решето (special-q, алгебраическая сторона) -------------
    // Перебирает простые q в [q_lo,q_hi], для каждого корня s полинома по модулю
    // q решёт по решётке идеала (q,s). Возвращает соотношения, где этот идеал
    // вынесен в lp_alg (ключ alg_lp_key(q,s)); фильтр больших простых потом
    // склеивает их между собой.
    std::vector<Relation> run_special_q(size_t target_rows, u32 q_lo, u32 q_hi,
                                        std::function<void(const std::string &)> status_cb)
    {
        m_target = target_rows;
        m_status_cb = status_cb;
        m_start = std::chrono::steady_clock::now();
        m_last_status = m_start;
        m_done.store(false);
        m_stat_hot.store(0);
        m_stat_accepted.store(0);
        {
            std::lock_guard<std::mutex> lock(m_mutex);
            m_relations.clear();
            m_seen.clear();
        }

        if (q_hi < q_lo)
            q_hi = q_lo;
        std::vector<u32> primes = sq_primes(q_lo, q_hi);
        std::atomic<size_t> next{0};
        const u32 nthreads = std::max(1u, ::bignum::cpu::worker_thread_count());
        std::vector<std::thread> workers;
        workers.reserve(nthreads);
        for (u32 t = 0; t < nthreads; ++t) {
            workers.emplace_back([this, t, &primes, &next]() {
                ::bignum::cpu::pin_current_thread(t);
                sq_worker(primes, next);
            });
        }
        for (auto &w : workers)
            if (w.joinable())
                w.join();

        std::lock_guard<std::mutex> lock(m_mutex);
        std::vector<Relation> out;
        out.swap(m_relations);
        return out;
    }

    u32 last_b() const { return m_last_b.load(); }
    u64 stat_hot() const { return m_stat_hot.load(); }
    u64 stat_accepted() const { return m_stat_accepted.load(); }

private:
    const T &m_n;
    const PolyModel<T> &m_model;
    const GnfsParams &m_params;
    const FactorBase &m_fb;
    int m_d = 5;
    u32 m_bits = 0;

    std::vector<long double> m_ld_coeffs;
    std::vector<bool> m_neg_coeffs;
    std::vector<U256> m_coeff_u256;
    long double m_ld_m = 0.0L;
    double m_log2_m = 0.0;
    std::vector<u32> m_rat_m_mod;
    std::vector<u32> m_pp_rat_mod; // m mod p^k для FbPower рациональной стороны
    std::vector<double> m_inv_rat, m_inv_alg, m_inv_pp_rat, m_inv_pp_alg;
    // m может не влезать в u64: при 320-400 битах и d = 5…6 это 2^64…2^80.
    // Рациональная норма |a - b*m| всё равно помещается в 128 бит
    // (m < 2^118 и b*m < 2^124), поэтому храним m в 128 битах.
    bool m_m_u128_fits = false;
    unsigned __int128 m_m_u128 = 0;
    u32 m_m_shift = 0;
    u32 m_a_bits = 0;
    u64 m_lp_rat2 = 0;
    u64 m_lp_alg2 = 0;
    u64 m_rat_bound = 1;   // верхняя граница простых РФБ
    u64 m_alg_bound = 1;   // верхняя граница простых АФБ

    size_t m_target = 0;
    u32 m_max_b = 1;
    std::atomic<u64> m_b_counter{1};
    std::atomic<u32> m_last_b{0};
    std::atomic<bool> m_done{false};

    std::mutex m_mutex;
    std::vector<Relation> m_relations;
    std::unordered_set<u64> m_seen;

    std::function<void(const std::string &)> m_status_cb;
    std::chrono::steady_clock::time_point m_start;
    std::chrono::steady_clock::time_point m_last_status;

    std::atomic<u64> m_stat_hot{0};
    std::atomic<u64> m_stat_accepted{0};
    u64 m_last_have = 0;
    u32 m_last_b_stat = 0;
    u32 m_slow_windows = 0;

    // --- пороги по логам ----------------------------------------------------

    void eval_alg_ld(i64 a, u32 b, long double &val) const
    {
        const int d = m_d;
        const long double x = static_cast<long double>(a) / static_cast<long double>(b);
        long double f = m_ld_coeffs[static_cast<size_t>(d)];
        for (int i = d - 1; i >= 0; --i)
            f = f * x + m_ld_coeffs[static_cast<size_t>(i)];
        long double bd = 1.0L;
        for (int i = 0; i < d; ++i)
            bd *= static_cast<long double>(b);
        val = f * bd;
    }

    // Порог в фиксированной точке (единица — 1/256 бита). Позиция «горячая»,
    // если накопленный лог покрывает норму за вычетом двух больших простых с
    // небольшим запасом kSlackBits (логи в таблице точные, поэтому запас нужен
    // только на округление, на кратности за пределами окна и на разброс |F|
    // внутри блока).
    static constexpr int kSlackBits = 3;

    int alg_threshold(i64 a, u32 b) const
    {
        long double v = 0.0L;
        eval_alg_ld(a, b, v);
        const double lp2 = 2.0 * std::log2(static_cast<double>(m_params.lp_alg));
        const double lg = std::log2(static_cast<double>(std::fabs(v)) + 1.0L);
        const int th = static_cast<int>(std::lround(
            (lg - lp2 - static_cast<double>(kSlackBits)) * static_cast<double>(kLogScale)));
        return std::max(0, th);
    }

    int rat_threshold(u32 b) const
    {
        const double lp2 = 2.0 * std::log2(static_cast<double>(m_params.lp_rat));
        const double lg = m_log2_m + std::log2(static_cast<double>(b));
        const int th = static_cast<int>(std::lround(
            (lg - lp2 - static_cast<double>(kSlackBits)) * static_cast<double>(kLogScale)));
        return std::max(0, th);
    }

    // --- кофактор -----------------------------------------------------------

    // Остаток <= lp^2: годятся только 1 или 2 простых не больше lp.
    //
    // Важное наблюдение, позволяющее обойтись без проверок на простоту:
    // остаток уже разделён на все простые факторной базы, поэтому все его
    // простые делители больше fb_bound. Если fb_bound^2 > lp, то
    //   * rem <= lp   => rem — простое (иначе у него был бы делитель <= sqrt(lp)
    //     < fb_bound, который уже вычеркнут);
    //   * p, q <= lp  => каждое из них простое по той же причине.
    // Поэтому полная проверка Миллера-Рабина нужна только когда
    // fb_bound^2 <= lp (у нас не бывает) или для страховки в отладочном пути.
    bool cofactor_fast_path(u64 lp, u64 fb_bound) const
    {
        return fb_bound * fb_bound > lp;
    }

    bool finish_cofactor(u64 rem, u64 lp, u64 fb_bound,
                         std::vector<std::pair<u32, u16>> &out, int max_lp = 2) const
    {
        out.clear();
        if (rem <= 1)
            return rem == 1;
        if (max_lp <= 0)
            return false; // требуется полная гладкость (0 больших простых)
        if (lp > 0x7FFFFFFFull)
            lp = 0x7FFFFFFFull;
        const u64 lp2 = lp * lp;
        if (rem > lp2)
            return false;
        const bool fast = cofactor_fast_path(lp, fb_bound);
        if (rem <= lp) {
            if (!fast && !is_prime64(rem))
                return false;
            out.push_back({static_cast<u32>(rem), 1});
            return true;
        }
        // Все простые <= fb_bound из остатка уже вычеркнуты решетом, поэтому
        // составное rem обязано быть >= fb_bound^2. Если оно меньше — это
        // простое > lp (не годится для 1..2 LP), и дорогие Миллер—Рабин и
        // Полларда-ро не нужны.
        if (fast && rem < fb_bound * fb_bound)
            return false;
        // rem > lp: остаётся не меньше двух простых. Для special-q разрешаем не
        // более одного большого простого — иначе получаются 3-LP соотношения,
        // которые почти не склеиваются фильтром.
        if (max_lp < 2)
            return false;
        // rem > lp: простое не годится (его значение больше lp).
        if (is_probable_prime2(rem))
            return false;
        const u64 p = brent_split64(rem);
        if (p == 0 || p == 1 || p == rem)
            return false;
        const u64 q = rem / p;
        if (p > lp || q > lp)
            return false;
        if (!fast && (!is_prime64(p) || !is_prime64(q)))
            return false;
        const u32 lo = static_cast<u32>(std::min(p, q));
        const u32 hi = static_cast<u32>(std::max(p, q));
        if (lo == hi)
            out.push_back({lo, 2});
        else {
            out.push_back({lo, 1});
            out.push_back({hi, 1});
        }
        return true;
    }

    bool finish_alg_cofactor(u64 rem, u64 lp, u64 fb_bound, i64 a, u32 b,
                             std::vector<std::pair<u64, u16>> &out,
                             int max_lp = 2) const
    {
        out.clear();
        std::vector<std::pair<u32, u16>> plain;
        if (!finish_cofactor(rem, lp, fb_bound, plain, max_lp))
            return false;
        const u64 a_mod_q_base = static_cast<u64>(a < 0 ? -static_cast<u64>(a) : static_cast<u64>(a));
        for (const auto &e : plain) {
            const u32 q = e.first;
            const u32 bb = b % q;
            if (bb == 0)
                return false; // q | b: тогда q | a, пары с gcd>1 отбрасываются выше
            u64 am = a_mod_q_base % q;
            if (a < 0 && am != 0)
                am = q - am;
            const u32 inv = static_cast<u32>(inv_mod64(bb, q));
            const u32 s = static_cast<u32>(am * inv % q);
            out.push_back({alg_lp_key(q, s), e.second});
        }
        std::sort(out.begin(), out.end(),
                  [](const auto &x, const auto &y) { return x.first < y.first; });
        return true;
    }

    // --- нормы --------------------------------------------------------------

    bool rational_norm(i64 a, u32 b, unsigned __int128 &out, bool &neg) const
    {
        if (!m_m_u128_fits)
            return false;
        const u32 bm_bits = m_m_shift + static_cast<u32>(std::bit_width(static_cast<u64>(b)));
        if (bm_bits + 2 >= 126)
            return false;
        const unsigned __int128 bm = m_m_u128 * b;
        const unsigned __int128 ua =
            static_cast<unsigned __int128>(a < 0 ? -a : a);
        if (a >= 0) {
            neg = ua < bm;
            out = neg ? (bm - ua) : (ua - bm);
        } else {
            neg = true;
            out = bm + ua;
        }
        return out != 0;
    }

    void prepare_weights(u32 b, std::vector<U256> &w) const
    {
        const int d = m_d;
        w.assign(static_cast<size_t>(d) + 1, U256(1));
        for (int i = 0; i <= d; ++i) {
            U256 v = m_coeff_u256[static_cast<size_t>(i)];
            for (int k = 0; k < d - i; ++k)
                v.mul_small(b);
            w[static_cast<size_t>(i)] = v;
        }
    }

    // |F(a,b)| в U256 при m_w[i] = |c_i| b^(d-i), с учётом знаков c_i.
    bool algebraic_norm(i64 a, const std::vector<U256> &w, U256 &out256, bool &neg) const
    {
        const int d = m_d;
        const u64 ua = static_cast<u64>(a < 0 ? -a : a);
        const u64 y = ua * ua;
        const auto coeff_neg = [&](size_t i) {
            return !m_neg_coeffs.empty() && i < m_neg_coeffs.size() && m_neg_coeffs[i];
        };
        const auto add_signed = [](U256 &pos, U256 &negv, const U256 &term, bool tneg) {
            if (tneg)
                negv.add(term);
            else
                pos.add(term);
        };
        const auto normalize = [](U256 &pos, U256 &negv) {
            if (pos >= negv) {
                pos.sub(negv);
                negv = U256(0);
            } else {
                negv.sub(pos);
                pos = U256(0);
            }
        };
        U256 ep(0), en(0), op(0), on(0);
        {
            const int J = d / 2;
            add_signed(ep, en, w[static_cast<size_t>(2 * J)], coeff_neg(static_cast<size_t>(2 * J)));
            for (int j = J - 1; j >= 0; --j) {
                ep.mul_u64(y);
                en.mul_u64(y);
                add_signed(ep, en, w[static_cast<size_t>(2 * j)],
                           coeff_neg(static_cast<size_t>(2 * j)));
                normalize(ep, en);
            }
        }
        if (d >= 1) {
            const int Jo = (d - 1) / 2;
            add_signed(op, on, w[static_cast<size_t>(2 * Jo + 1)],
                       coeff_neg(static_cast<size_t>(2 * Jo + 1)));
            for (int j = Jo - 1; j >= 0; --j) {
                op.mul_u64(y);
                on.mul_u64(y);
                add_signed(op, on, w[static_cast<size_t>(2 * j + 1)],
                           coeff_neg(static_cast<size_t>(2 * j + 1)));
                normalize(op, on);
            }
            op.mul_u64(ua);
            on.mul_u64(ua);
            if (a < 0)
                std::swap(op, on);
        }
        U256 pos = ep, negv = en;
        pos.add(op);
        negv.add(on);
        if (pos >= negv) {
            neg = false;
            out256 = pos;
            out256.sub(negv);
        } else {
            neg = true;
            out256 = negv;
            out256.sub(pos);
        }
        return !out256.is_zero();
    }

    // --- сборка одного соотношения ------------------------------------------

    // Запись алгебраического показателя.
    // Пары с b = 0 (mod p) при p | c_d дают проективный корень: в кольце
    // Z[alpha] элемент a - b*alpha там сравним с a != 0, то есть обратим
    // (показатель 0). Идеал знаменателя J = (1, alpha)^-1 состоит только из
    // таких проективных простых, и по зависимости он даёт J^-P, где P — число
    // пар; P чётно благодаря столбцу lc_parity, поэтому J^-P — квадрат и в
    // матрице его учитывать не нужно. Конечные идеалы (p, alpha - r) при
    // p | c_d получают обычный показатель v_p(F) без сдвигов.
    void push_alg_pow(u32 idx, u16 cnt, Relation &out) const
    {
        if (cnt == 0)
            return;
        if (m_fb.alg[idx].r == kProjectiveRoot)
            return;
        out.alg_idx.push_back(idx);
        out.alg_pow.push_back(cnt);
    }

    // Привести (индекс, степень) к возрастанию индексов и сложить повторы:
    // решето выдаёт попадания в произвольном порядке, а фильтр (merge_pairs)
    // и матрица (чётность по столбцу) требуют упорядоченного списка без
    // повторов. Иначе merge_pairs даёт мусор, а sort+unique в матрице теряет
    // чётность (две копии столбца превращаются в одну).
    static void normalize_exp(std::vector<u32> &idx, std::vector<u16> &pow)
    {
        const size_t n = idx.size();
        if (n < 2)
            return;
        std::vector<std::pair<u32, u16>> v(n);
        for (size_t i = 0; i < n; ++i)
            v[i] = {idx[i], pow[i]};
        std::sort(v.begin(), v.end());
        idx.clear();
        pow.clear();
        idx.reserve(n);
        pow.reserve(n);
        for (size_t i = 0; i < n;) {
            size_t j = i;
            u32 sum = 0;
            while (j < n && v[j].first == v[i].first) {
                sum += v[j].second;
                ++j;
            }
            if (sum) {
                idx.push_back(v[i].first);
                pow.push_back(static_cast<u16>(sum));
            }
            i = j;
        }
    }

    bool make_relation(i64 a, u32 b, const std::vector<U256> &w,
                       const std::vector<u32> &rat_hits,
                       const std::vector<u32> &alg_hits, Relation &out) const
    {
        out = Relation{};

        // --- рациональная сторона: |a - b*m| ---
        unsigned __int128 rrem = 0;
        bool rat_neg = false;
        if (!rational_norm(a, b, rrem, rat_neg))
            return false;
        for (u32 idx : rat_hits) {
            const u32 p = m_fb.rat[idx].p;
            u16 cnt = 0;
            while ((rrem % p) == 0) {
                rrem /= p;
                ++cnt;
                if (cnt > 64)
                    break;
            }
            if (cnt) {
                out.rat_idx.push_back(idx);
                out.rat_pow.push_back(cnt);
            }
        }
        if ((rrem >> 64) != 0)
            return false; // остаток заведомо больше lp^2
        const u64 r_rem = static_cast<u64>(rrem);
        if (r_rem > m_lp_rat2)
            return false;
        if (cofactor_fast_path(m_params.lp_rat, m_rat_bound) && r_rem > m_params.lp_rat
            && r_rem < m_rat_bound * m_rat_bound)
            return false; // остаток — простое > lp_rat

        // --- алгебраическая сторона: |F(a,b)| ---
        U256 rem256;
        bool alg_neg = false;
        if (!algebraic_norm(a, w, rem256, alg_neg))
            return false;
        for (u32 idx : alg_hits) {
            const u32 p = m_fb.alg[idx].p;
            u16 cnt = 0;
            while (cnt < 64 && rem256.try_div_u32(p))
                ++cnt;
            push_alg_pow(idx, cnt, out);
        }
        if (!rem256.fits_u64())
            return false; // остаток заведомо больше lp^2
        const u64 a_rem = rem256.low64();
        if (a_rem > m_lp_alg2)
            return false;
        if (cofactor_fast_path(m_params.lp_alg, m_alg_bound) && a_rem > m_params.lp_alg
            && a_rem < m_alg_bound * m_alg_bound)
            return false; // остаток — простое > lp_alg

        // Дорогой разбор кофакторов (проверка простоты и Поллард-ро) делаем
        // только после дешёвых отсечек обеих сторон. Сначала алгебраическая:
        // она отсеивает большинство оставшихся кандидатов, и тогда разбор
        // рационального кофактора не нужен вовсе.
        if (!finish_alg_cofactor(a_rem, m_params.lp_alg, m_alg_bound, a, b, out.lp_alg))
            return false;
        if (!finish_cofactor(r_rem, m_params.lp_rat, m_rat_bound, out.lp_rat))
            return false;

        normalize_exp(out.rat_idx, out.rat_pow);
        normalize_exp(out.alg_idx, out.alg_pow);
        out.ab.push_back({a, b});
        out.rat_neg = rat_neg;
        out.alg_neg = alg_neg;
        return true;
    }

    // Соотношение из special-q решета: в норме F(a,b) заранее известен простой
    // идеал (q,s), его степень выносится отдельно (ключ идеала — LP алгебры).
    bool make_relation_sq(i64 a, u32 b, u32 q, u32 s, const std::vector<U256> &w,
                          const std::vector<u32> &rat_hits,
                          const std::vector<u32> &alg_hits, Relation &out) const
    {
        out = Relation{};

        unsigned __int128 rrem = 0;
        bool rat_neg = false;
        if (!rational_norm(a, b, rrem, rat_neg))
            return false;
        for (u32 idx : rat_hits) {
            const u32 p = m_fb.rat[idx].p;
            u16 cnt = 0;
            while ((rrem % p) == 0) {
                rrem /= p;
                ++cnt;
                if (cnt > 64)
                    break;
            }
            if (cnt) {
                out.rat_idx.push_back(idx);
                out.rat_pow.push_back(cnt);
            }
        }
        if ((rrem >> 64) != 0)
            return false;
        if (!finish_cofactor(static_cast<u64>(rrem), m_params.lp_rat, m_rat_bound,
                             out.lp_rat, sq_rlp()))
            return false;

        U256 rem256;
        bool alg_neg = false;
        if (!algebraic_norm(a, w, rem256, alg_neg))
            return false;
        u16 qexp = 0;
        while (qexp < 64 && rem256.try_div_u32(q))
            ++qexp;
        if (qexp == 0)
            return false; // точка не из решётки идеала (q,s)
        for (u32 idx : alg_hits) {
            const u32 p = m_fb.alg[idx].p;
            u16 cnt = 0;
            while (cnt < 64 && rem256.try_div_u32(p))
                ++cnt;
            push_alg_pow(idx, cnt, out);
        }
        if (!rem256.fits_u64())
            return false;
        if (!finish_alg_cofactor(rem256.low64(), m_params.lp_alg, m_alg_bound, a, b,
                                 out.lp_alg, sq_alp()))
            return false;

        out.lp_alg.push_back({alg_lp_key(q, s), qexp});
        std::sort(out.lp_alg.begin(), out.lp_alg.end(),
                  [](const auto &x, const auto &y) { return x.first < y.first; });

        normalize_exp(out.rat_idx, out.rat_pow);
        normalize_exp(out.alg_idx, out.alg_pow);
        out.ab.push_back({a, b});
        out.rat_neg = rat_neg;
        out.alg_neg = alg_neg;
        return true;
    }

    void report_status(u32 b)
    {
        if (!m_status_cb)
            return;
        std::lock_guard<std::mutex> lock(m_mutex);
        const auto now = std::chrono::steady_clock::now();
        if (now - m_last_status < std::chrono::milliseconds(800))
            return;
        m_last_status = now;
        const double secs = std::chrono::duration<double>(now - m_start).count();
        const size_t have = m_relations.size();

        // Признак исчерпания области: удельный выход соотношений на единицу b
        // упал почти до нуля. Иначе решето будет перебирать b до жёсткого
        // предела, тратя время впустую.
        if (b > m_last_b_stat) {
            const double dr = static_cast<double>(have - m_last_have)
                              / static_cast<double>(b - m_last_b_stat);
            if (dr < 0.02)
                ++m_slow_windows;
            else
                m_slow_windows = 0;
            m_last_have = have;
            m_last_b_stat = b;
            if (m_slow_windows >= 10)
                m_done.store(true, std::memory_order_relaxed);
        }
        const double rate = (secs > 0.5) ? static_cast<double>(have) / secs : 0.0;
        m_status_cb("GNFS: решето: " + std::to_string(have) + " / "
                    + std::to_string(m_target) + " соотношений, b=" + std::to_string(b) + ", "
                    + std::to_string(static_cast<u64>(rate)) + " строк/с, горячих "
                    + std::to_string(m_stat_hot.load()) + ", принято "
                    + std::to_string(m_stat_accepted.load()));
    }

    // --- специальное решето (алгебраические special-q) ----------------------
    // Проверка попадания малого простого в горячую позицию (проход 2): вместо
    // повторного перечисления малых простых по тайлу тестируем сравнение
    // c1*u + c2*v = 0 (mod p) только для горячих точек.
    struct SqHitTest
    {
        u32 idx;
        u32 p;
        u32 c1;
        u32 c2;
        u64 inv; // floor((2^64-1)/p) для проверки делимости умножением
        bool alg() const { return (idx >> 31) != 0; }
        u32 index() const { return idx & 0x7FFFFFFFu; }
    };

    static SqHitTest make_hit_test(u32 idx, u32 p, u32 c1, u32 c2, bool alg)
    {
        SqHitTest t;
        t.idx = idx | (alg ? 0x80000000u : 0u);
        t.p = p;
        t.c1 = c1;
        t.c2 = c2;
        t.inv = ~0ull / static_cast<u64>(p);
        return t;
    }

    struct SqCtx
    {
        // Логи и отметки — на ОДИН L1-тайл (32768 ячеек), а не на всю область:
        // тайл обрабатывается целиком (бакет + малые простые + горячие +
        // проход 2), пока ratv/algv ещё в L1d-кэше.
        std::vector<u16> ratv, algv;
        std::vector<u8> hotmark;
        std::vector<u32> hotid;
        std::vector<u32> hot;
        std::vector<Relation> local;
        std::vector<U256> weights;
        // Предвычисленные конгруэнции (базис решётки) для всех элементов
        // факторной базы: считаются в первом проходе, используются во втором,
        // чтобы не вызывать inv_mod64 и приведение по Гауссу повторно.
        std::vector<SqCong> cong_rat, cong_alg, cong_pp_rat, cong_pp_alg;
        // Классификация факторной базы по порогу L1 (не зависит от q).
        std::vector<u32> small_rat, small_alg, small_pp_rat, small_pp_alg;
        // Текущее смещение u-точки в первой строке очередного тайла для
        // построчного перечисления малых простых (sq_enum_rows).
        std::vector<i64> off_rat, off_alg, off_pp_rat, off_pp_alg;
        bool classified = false;
        // Бакеты больших простых по L1-тайлам: непрерывный массив на тайл
        // (упаковано off | val<<32), чтобы обход шёл последовательно по
        // памяти, а не по связным спискам через всю область.
        std::vector<std::vector<u64>> bk_tiles;
        // Плоские списки точных делителей горячих позиций (большие простые).
        std::vector<u32> h_head, h_next, h_val, h_cnt;
        // Карты строка тайла/смещение строки в тайле (без деления в push_big).
        std::vector<u32> row_tile, row_off;
        // Сравнения для малых простых (проход 2 по горячим точкам).
        std::vector<SqHitTest> small_tests;
    };

    // Предел чанка в ячейках (u,v): 32768 * 2 байта = 64 КБ на массив логов.
    static constexpr size_t kL1Size = 32768;
    static constexpr u32 kNone32 = 0xFFFFFFFFu;

    int sq_alp() const { return sq_effective_alp(sq_cfg(), m_bits); }
    int sq_rlp() const { return sq_effective_rlp(sq_cfg(), m_bits); }

    static u32 sq_mod(i64 x, u32 p)
    {
        i64 m = x % static_cast<i64>(p);
        if (m < 0)
            m += p;
        return static_cast<u32>(m);
    }

    void sq_worker(const std::vector<u32> &primes, std::atomic<size_t> &next)
    {
        SqCtx ctx;
        while (!m_done.load(std::memory_order_relaxed) && !stop_requested()) {
            const size_t qi = next.fetch_add(1, std::memory_order_relaxed);
            if (qi >= primes.size())
                break;
            const u32 q = primes[qi];
            std::vector<u32> cm(m_model.coeffs.size());
            for (size_t i = 0; i < cm.size(); ++i)
                cm[i] = coeff_mod_u32(m_model, i, q);
            auto roots = poly_roots_mod_p(cm, q);
            for (u32 s : roots) {
                // Простой корень: f'(s) != 0 (q неразветвлён).
                u64 dv = 0;
                for (size_t i = cm.size(); i-- > 1;)
                    dv = (dv * s + static_cast<u64>(i) * cm[i]) % q;
                if (dv == 0)
                    continue;
                sq_run_q(q, s, ctx);
                if (m_done.load(std::memory_order_relaxed) || stop_requested())
                    break;
            }
            sq_report(q);
        }
    }

    void sq_run_q(u32 q, u32 s, SqCtx &ctx)
    {
        const SqBasis B = sq_reduce(q, s);
        // Область special-q берём заметно шире линейного решета: на один q нужно
        // несколько соотношений, иначе идеал (q,s) не с чем склеить в фильтре.
        // Чем шире область, тем больше точек решётки ~ area/q на один q.
        // Перекос области тот же, что у линейного решета: |a| ~ skew*|b|.
        const double skew = (m_model.skew > 0.0) ? m_model.skew : 1.0;
        const double skew_sqrt = std::sqrt(skew);
        // Приведённый базис идеала растёт как sqrt(q), поэтому фиксированный
        // предел A_lim с ростом q отсекал всё большую долю области: число
        // точек на идеал падало как ~1/q, и идеалы переставали склеиваться в
        // фильтре. Расширяем предел вместе с q (с запасом 1.25), а число ячеек
        // на один q по-прежнему ограничивает maxbox.
        const double q_growth = std::sqrt(
            std::max(1.0, static_cast<double>(q)
                              / static_cast<double>(std::max<u32>(1u, m_params.bound_alg))));
        const double adapt = 1.25 * q_growth;
        const i64 A_lim = static_cast<i64>(
            static_cast<double>(m_params.sieve_A)
            * static_cast<double>(std::max<i64>(1, sq_cfg().amul)) * skew_sqrt * adapt);
        const i64 B_lim = static_cast<i64>(
            static_cast<double>(m_params.sieve_A)
            * static_cast<double>(std::max<i64>(1, sq_cfg().amul)) / skew_sqrt * adapt);
        const auto iabs = [](i64 x) { return x < 0 ? -x : x; };
        // Балансировка (U,V) по длинам векторов приведённого базиса с учётом
        // перекоса: L = max(|a|/sqrt(skew), |b|*sqrt(skew)). Раньше брался один
        // максимум M по обеим координатам обоих векторов, и прямоугольник
        // растягивался по skew, не глядя на ориентацию базиса. Теперь стороны
        // относятся как U:V = L2:L1, чтобы углы (u,v) имели одинаковую норму.
        const double la1 = std::fabs(static_cast<double>(B.a1));
        const double lb1 = std::fabs(static_cast<double>(B.b1));
        const double la2 = std::fabs(static_cast<double>(B.a2));
        const double lb2 = std::fabs(static_cast<double>(B.b2));
        const double L1 = std::max({1e-9, la1 / skew_sqrt, lb1 * skew_sqrt});
        const double L2 = std::max({1e-9, la2 / skew_sqrt, lb2 * skew_sqrt});
        const i64 kMaxBox = sq_cfg().maxbox > 0 ? sq_cfg().maxbox
                                                : static_cast<i64>(m_params.maxbox);
        auto box_area = [](i64 u, i64 v) {
            return static_cast<__int128>(2 * u + 1) * static_cast<__int128>(2 * v + 1);
        };
        double uf = std::sqrt(static_cast<double>(kMaxBox) * 0.25 * L2 / L1);
        double vf = std::sqrt(static_cast<double>(kMaxBox) * 0.25 * L1 / L2);
        // Не выходим за пределы области линейного решета (A_lim, B_lim).
        const double max_a = uf * la1 + vf * la2;
        const double max_b = uf * lb1 + vf * lb2;
        double fit = 1.0;
        if (max_a > static_cast<double>(A_lim))
            fit = std::min(fit, static_cast<double>(A_lim) / max_a);
        if (max_b > static_cast<double>(B_lim))
            fit = std::min(fit, static_cast<double>(B_lim) / max_b);
        uf *= fit;
        vf *= fit;
        i64 U = std::max<i64>(1, static_cast<i64>(uf));
        i64 V = std::max<i64>(1, static_cast<i64>(vf));
        while (box_area(U, V) > static_cast<__int128>(kMaxBox)) {
            if (U <= 1 && V <= 1)
                break;
            // Уменьшаем сторону с большей эффективной протяжённостью.
            if (static_cast<double>(U) * L1 >= static_cast<double>(V) * L2) {
                if (U > 1)
                    --U;
                else
                    --V;
            } else {
                if (V > 1)
                    --V;
                else
                    --U;
            }
        }
        U = std::max<i64>(1, U);
        V = std::max<i64>(1, V);

        const i64 u_lo = -U, u_hi = U, v_lo = -V, v_hi = V;
        const i64 Du = u_hi - u_lo + 1;
        const i64 Dv = v_hi - v_lo + 1;
        // L1-тайл — полоса строк v, не больше sq_tile_cells() (32768) ячеек.
        // Большие простые перечисляются один раз на весь прямоугольник и
        // раскладываются в бакеты этих тайлов; внутренний цикл идёт по тайлам,
        // пока ratv/algv в L1d.
        const i64 Rc = std::getenv("GNFS_SQ_NOCHUNK")
                           ? Dv
                           : std::min<i64>(Dv, std::max<i64>(1, sq_tile_cells() / Du));
        const i64 nchunks = (Dv + Rc - 1) / Rc;
        const size_t chunk_cells = static_cast<size_t>(Rc * Du);
        // +1 ячейка — фиктивная (dummy) для безусловной записи промахов
        // построчного шага (см. sq_enum_rows_add).
        ctx.ratv.assign(chunk_cells + 1, 0);
        ctx.algv.assign(chunk_cells + 1, 0);
        ctx.hotmark.assign(chunk_cells, 0);
        ctx.hotid.assign(chunk_cells, 0);
        ctx.hot.clear();
        auto lpos = [&](i64 u, i64 rvl) {
            return static_cast<size_t>(rvl * Du + (u - u_lo));
        };

        // --- конгруэнции (один inv_mod64 + Гаусс на элемент ФБ, раз на q) ---
        if (ctx.cong_rat.size() != m_fb.rat.size())
            ctx.cong_rat.assign(m_fb.rat.size(), SqCong{});
        if (ctx.cong_alg.size() != m_fb.alg.size())
            ctx.cong_alg.assign(m_fb.alg.size(), SqCong{});
        if (ctx.cong_pp_rat.size() != m_fb.pp_rat.size())
            ctx.cong_pp_rat.assign(m_fb.pp_rat.size(), SqCong{});
        if (ctx.cong_pp_alg.size() != m_fb.pp_alg.size())
            ctx.cong_pp_alg.assign(m_fb.pp_alg.size(), SqCong{});

        // --- классификация ФБ по порогу L1 (не зависит от q) ---
        if (!ctx.classified) {
            ctx.small_rat.clear();
            ctx.small_alg.clear();
            ctx.small_pp_rat.clear();
            ctx.small_pp_alg.clear();
            for (u32 i = 0; i < m_fb.rat.size(); ++i)
                if (m_fb.rat[i].p < kL1Size)
                    ctx.small_rat.push_back(i);
            for (u32 i = 0; i < m_fb.alg.size(); ++i)
                if (m_fb.alg[i].p < kL1Size)
                    ctx.small_alg.push_back(i);
            for (u32 i = 0; i < m_fb.pp_rat.size(); ++i)
                if (m_fb.pp_rat[i].mod < kL1Size)
                    ctx.small_pp_rat.push_back(i);
            for (u32 i = 0; i < m_fb.pp_alg.size(); ++i)
                if (m_fb.pp_alg[i].mod < kL1Size)
                    ctx.small_pp_alg.push_back(i);
            ctx.classified = true;
        }

        // Теги бакета: 0 — rat, 1 — alg, 2 — pp_rat, 3 — pp_alg.
        constexpr u32 kTagShift = 30;
        constexpr u32 kIdxMask = (1u << kTagShift) - 1u;
        if (ctx.bk_tiles.size() != static_cast<size_t>(nchunks))
            ctx.bk_tiles.resize(static_cast<size_t>(nchunks));
        for (auto &tv : ctx.bk_tiles)
            tv.clear();
        ctx.row_tile.resize(static_cast<size_t>(Dv));
        ctx.row_off.resize(static_cast<size_t>(Dv));
        for (i64 rv = 0; rv < Dv; ++rv) {
            const i64 ch = rv / Rc;
            ctx.row_tile[static_cast<size_t>(rv)] = static_cast<u32>(ch);
            ctx.row_off[static_cast<size_t>(rv)] =
                static_cast<u32>((rv - ch * Rc) * Du);
        }
        auto push_big = [&](i64 u, i64 v, u32 val) {
            const size_t rv = static_cast<size_t>(v - v_lo);
            const u32 ch = ctx.row_tile[rv];
            const u32 off = ctx.row_off[rv] + static_cast<u32>(u - u_lo);
            ctx.bk_tiles[ch].push_back((static_cast<u64>(val) << 32) | off);
        };

        // Большие простые (p >= 2^15) перечисляем один раз на весь
        // прямоугольник [-U,U] x [-V,V] и складываем в бакеты L1-тайлов;
        // малые просеиваются позже по тайлам.
        ctx.small_tests.clear();
        for (u32 i = 0; i < m_fb.rat.size(); ++i) {
            const u32 p = m_fb.rat[i].p;
            const u32 r = m_rat_m_mod[i];
            const double invp = m_inv_rat[i];
            const u32 c1 = sq_mod_inv(B.a1 - static_cast<i64>(r) * B.b1, p, invp);
            const u32 c2 = sq_mod_inv(B.a2 - static_cast<i64>(r) * B.b2, p, invp);
            const SqCong sc = sq_make_cong_prime(p, c1, c2, Du, Dv, true);
            if (p < kL1Size) {
                ctx.cong_rat[i] = sc;
                ctx.small_tests.push_back(make_hit_test(i, p, c1, c2, false));
                continue;
            }
            sq_enum_cong(sc, u_lo, u_hi, v_lo, v_hi,
                          [&](i64 u, i64 v) { push_big(u, v, (0u << kTagShift) | i); });
        }
        for (u32 i = 0; i < m_fb.alg.size();) {
            const u32 p = m_fb.alg[i].p;
            u32 i1 = i + 1;
            while (i1 < m_fb.alg.size() && m_fb.alg[i1].p == p)
                ++i1;
            const u32 group = i1 - i;
            auto cvals = [&](u32 idx, u32 &c1, u32 &c2) {
                const u32 r = m_fb.alg[idx].r;
                const double invp = m_inv_alg[idx];
                // Проективный корень (p | c_d): условие p | F — это p | b, т.е.
                // B.b1*u + B.b2*v = 0 (mod p).
                c1 = (r == kProjectiveRoot)
                         ? sq_mod_inv(B.b1, p, invp)
                         : sq_mod_inv(B.a1 - static_cast<i64>(r) * B.b1, p, invp);
                c2 = (r == kProjectiveRoot)
                         ? sq_mod_inv(B.b2, p, invp)
                         : sq_mod_inv(B.a2 - static_cast<i64>(r) * B.b2, p, invp);
            };
            auto emit_cong = [&](u32 idx, const SqCong &sc, u32 c1, u32 c2) {
                if (p < kL1Size) {
                    ctx.cong_alg[idx] = sc;
                    ctx.small_tests.push_back(make_hit_test(idx, p, c1, c2, true));
                    return;
                }
                sq_enum_cong(sc, u_lo, u_hi, v_lo, v_hi, [&](i64 u, i64 v) {
                    push_big(u, v, (1u << kTagShift) | idx);
                });
            };
            if (group == 1) {
                u32 c1 = 0, c2 = 0;
                cvals(i, c1, c2);
                const SqCong sc = sq_make_cong_prime(p, c1, c2, Du, Dv, true);
                emit_cong(i, sc, c1, c2);
                i = i1;
                continue;
            }
            // Несколько корней одного простого p: обратные к c1 считаем
            // батчем (один расширенный Евклид на группу + умножения по
            // модулю p), это заметно дешевле k отдельных inv_mod_prime_u32.
            constexpr u32 kMaxGroup = 32;
            bool batch_ok = group <= kMaxGroup;
            u32 c1a[kMaxGroup], c2a[kMaxGroup];
            if (batch_ok) {
                for (u32 j = 0; j < group; ++j) {
                    cvals(i + j, c1a[j], c2a[j]);
                    if (c1a[j] == 0) {
                        batch_ok = false;
                        break;
                    }
                }
            }
            if (!batch_ok) {
                for (u32 idx = i; idx < i1; ++idx) {
                    u32 c1 = 0, c2 = 0;
                    cvals(idx, c1, c2);
                    const SqCong sc = sq_make_cong_prime(p, c1, c2, Du, Dv, true);
                    emit_cong(idx, sc, c1, c2);
                }
                i = i1;
                continue;
            }
            const double invp = m_inv_alg[i];
            auto mul_p = [&](u32 a, u32 b) {
                return sq_mod_inv(static_cast<i64>(static_cast<u64>(a) * b), p, invp);
            };
            u32 prefix[kMaxGroup + 1];
            u32 invs[kMaxGroup];
            prefix[0] = 1;
            for (u32 j = 0; j < group; ++j)
                prefix[j + 1] = mul_p(prefix[j], c1a[j]);
            u32 acc = inv_mod_prime_u32(prefix[group], p);
            for (u32 j = group; j-- > 0;) {
                invs[j] = mul_p(acc, prefix[j]);
                acc = mul_p(acc, c1a[j]);
            }
            for (u32 j = 0; j < group; ++j) {
                const u32 idx = i + j;
                const u32 t = mul_p(c2a[j], invs[j]);
                const u32 kk = (t == 0) ? 0u : (p - t);
                SqCong sc;
                sc.p = p;
                sq_finish_cong_from_k(sc, p, kk, Du, Dv, true);
                emit_cong(idx, sc, c1a[j], c2a[j]);
            }
            i = i1;
        }
        for (size_t k = 0; k < m_fb.pp_rat.size(); ++k) {
            const u32 p = m_fb.pp_rat[k].mod;
            const u32 r = m_pp_rat_mod[k];
            const double invp = m_inv_pp_rat[k];
            const u32 c1 = sq_mod_inv(B.a1 - static_cast<i64>(r) * B.b1, p, invp);
            const u32 c2 = sq_mod_inv(B.a2 - static_cast<i64>(r) * B.b2, p, invp);
            const SqCong sc = sq_make_cong(p, c1, c2, Du, Dv, true);
            if (p < kL1Size) {
                ctx.cong_pp_rat[k] = sc;
                continue;
            }
            sq_enum_cong(sc, u_lo, u_hi, v_lo, v_hi,
                          [&](i64 u, i64 v) { push_big(u, v, (2u << kTagShift) | static_cast<u32>(k)); });
        }
        for (size_t k = 0; k < m_fb.pp_alg.size(); ++k) {
            const u32 p = m_fb.pp_alg[k].mod;
            const u32 r = m_fb.pp_alg[k].root;
            const double invp = m_inv_pp_alg[k];
            const u32 c1 = sq_mod_inv(B.a1 - static_cast<i64>(r) * B.b1, p, invp);
            const u32 c2 = sq_mod_inv(B.a2 - static_cast<i64>(r) * B.b2, p, invp);
            const SqCong sc = sq_make_cong(p, c1, c2, Du, Dv, true);
            if (p < kL1Size) {
                ctx.cong_pp_alg[k] = sc;
                continue;
            }
            sq_enum_cong(sc, u_lo, u_hi, v_lo, v_hi,
                          [&](i64 u, i64 v) { push_big(u, v, (3u << kTagShift) | static_cast<u32>(k)); });
        }

        // Начальные смещения построчного перечисления малых простых.
        ctx.off_rat.resize(ctx.small_rat.size());
        ctx.off_alg.resize(ctx.small_alg.size());
        ctx.off_pp_rat.resize(ctx.small_pp_rat.size());
        ctx.off_pp_alg.resize(ctx.small_pp_alg.size());
        for (size_t s = 0; s < ctx.small_rat.size(); ++s)
            ctx.off_rat[s] = sq_row_offset(ctx.cong_rat[ctx.small_rat[s]], u_lo, v_lo);
        for (size_t s = 0; s < ctx.small_alg.size(); ++s)
            ctx.off_alg[s] = sq_row_offset(ctx.cong_alg[ctx.small_alg[s]], u_lo, v_lo);
        for (size_t s = 0; s < ctx.small_pp_rat.size(); ++s)
            ctx.off_pp_rat[s] =
                sq_row_offset(ctx.cong_pp_rat[ctx.small_pp_rat[s]], u_lo, v_lo);
        for (size_t s = 0; s < ctx.small_pp_alg.size(); ++s)
            ctx.off_pp_alg[s] =
                sq_row_offset(ctx.cong_pp_alg[ctx.small_pp_alg[s]], u_lo, v_lo);

        // Порог горячих позиций: остаток после q может содержать ещё до alp
        // больших простых на алгебраической стороне и до rlp на рациональной.
        const double lpq = std::log2(static_cast<double>(q));
        const double lpa2 =
            static_cast<double>(sq_alp()) * std::log2(static_cast<double>(m_params.lp_alg));
        const double lpr2 =
            static_cast<double>(sq_rlp()) * std::log2(static_cast<double>(m_params.lp_rat));
        const double slack = static_cast<double>(kSlackBits + 3);
        const i64 usamp[3] = {u_lo, (u_lo + u_hi) / 2, u_hi};
        std::vector<u32> rat_hits, alg_hits;

        for (i64 ch = 0; ch < nchunks; ++ch) {
            const i64 rv0 = ch * Rc;
            const i64 rv1 = std::min<i64>(Dv, rv0 + Rc);
            const i64 v0 = v_lo + rv0;
            const i64 rows = rv1 - rv0;
            const size_t nloc = static_cast<size_t>(rows * Du);
            std::fill_n(ctx.ratv.begin(), nloc, static_cast<u16>(0));
            std::fill_n(ctx.algv.begin(), nloc, static_cast<u16>(0));
            ctx.hot.clear();

            // --- бакет больших простых ---
            for (u64 e : ctx.bk_tiles[static_cast<size_t>(ch)]) {
                const u32 off = static_cast<u32>(e);
                const u32 val = static_cast<u32>(e >> 32);
                switch (val >> kTagShift) {
                case 0:
                    ctx.ratv[off] = static_cast<u16>(ctx.ratv[off] + m_fb.rat[val & kIdxMask].logp);
                    break;
                case 1:
                    ctx.algv[off] = static_cast<u16>(ctx.algv[off] + m_fb.alg[val & kIdxMask].logp);
                    break;
                case 2:
                    ctx.ratv[off] = static_cast<u16>(ctx.ratv[off] + m_fb.pp_rat[val & kIdxMask].logp);
                    break;
                default:
                    ctx.algv[off] = static_cast<u16>(ctx.algv[off] + m_fb.pp_alg[val & kIdxMask].logp);
                    break;
                }
            }

            // --- малые простые внутри L1-тайла ---
            // Обычные сравнения идут построчно с переносом смещения между
            // тайлами (sq_enum_rows): тайл не платит за инициализацию.
            // Редкие composite/gdir (pp_*) по-прежнему через sq_enum_cong.
            const size_t dummy_cell = chunk_cells;
            for (size_t s = 0; s < ctx.small_rat.size(); ++s) {
                const u32 i = ctx.small_rat[s];
                const SqCong &c = ctx.cong_rat[i];
                const u16 lp = m_fb.rat[i].logp;
                if (!c.gdir && c.ok) {
                    sq_enum_rows_add(c, ctx.off_rat[s], u_lo, Du, rows, lp, ctx.ratv,
                                     dummy_cell);
                    continue;
                }
                if (c.gdir) {
                    auto put_hit = [&](i64 u, i64 v) {
                        const size_t p = lpos(u, v - v0);
                        ctx.ratv[p] = static_cast<u16>(ctx.ratv[p] + lp);
                    };
                    sq_enum_cong(c, u_lo, u_hi, v0, v0 + rows - 1, put_hit);
                }
            }
            for (size_t s = 0; s < ctx.small_alg.size(); ++s) {
                const u32 i = ctx.small_alg[s];
                const SqCong &c = ctx.cong_alg[i];
                const u16 lp = m_fb.alg[i].logp;
                if (!c.gdir && c.ok) {
                    sq_enum_rows_add(c, ctx.off_alg[s], u_lo, Du, rows, lp, ctx.algv,
                                     dummy_cell);
                    continue;
                }
                if (c.gdir) {
                    auto put_hit = [&](i64 u, i64 v) {
                        const size_t p = lpos(u, v - v0);
                        ctx.algv[p] = static_cast<u16>(ctx.algv[p] + lp);
                    };
                    sq_enum_cong(c, u_lo, u_hi, v0, v0 + rows - 1, put_hit);
                }
            }
            for (size_t s = 0; s < ctx.small_pp_rat.size(); ++s) {
                const u32 k = ctx.small_pp_rat[s];
                const SqCong &c = ctx.cong_pp_rat[k];
                const u16 lp = m_fb.pp_rat[k].logp;
                if (!c.gdir && c.ok) {
                    sq_enum_rows_add(c, ctx.off_pp_rat[s], u_lo, Du, rows, lp, ctx.ratv,
                                     dummy_cell);
                    continue;
                }
                if (c.gdir) {
                    auto put_hit = [&](i64 u, i64 v) {
                        const size_t p = lpos(u, v - v0);
                        ctx.ratv[p] = static_cast<u16>(ctx.ratv[p] + lp);
                    };
                    sq_enum_cong(c, u_lo, u_hi, v0, v0 + rows - 1, put_hit);
                }
            }
            for (size_t s = 0; s < ctx.small_pp_alg.size(); ++s) {
                const u32 k = ctx.small_pp_alg[s];
                const SqCong &c = ctx.cong_pp_alg[k];
                const u16 lp = m_fb.pp_alg[k].logp;
                if (!c.gdir && c.ok) {
                    sq_enum_rows_add(c, ctx.off_pp_alg[s], u_lo, Du, rows, lp, ctx.algv,
                                     dummy_cell);
                    continue;
                }
                if (c.gdir) {
                    auto put_hit = [&](i64 u, i64 v) {
                        const size_t p = lpos(u, v - v0);
                        ctx.algv[p] = static_cast<u16>(ctx.algv[p] + lp);
                    };
                    sq_enum_cong(c, u_lo, u_hi, v0, v0 + rows - 1, put_hit);
                }
            }

            // --- горячие позиции тайла ---
            for (i64 rvl = 0; rvl < rows; ++rvl) {
                const i64 v = v0 + rvl;
                long double minr = 1e300L, mina = 1e300L;
                for (int t = 0; t < 3; ++t) {
                    const i64 a = usamp[t] * B.a1 + v * B.a2;
                    i64 b = usamp[t] * B.b1 + v * B.b2;
                    if (b <= 0)
                        b = 1;
                    const long double rv2 = std::fabs(static_cast<long double>(a)
                                                      - static_cast<long double>(b) * m_ld_m);
                    minr = std::min(minr, rv2);
                    long double av = 0.0L;
                    eval_alg_ld(a, static_cast<u32>(b), av);
                    mina = std::min(mina, std::fabs(av));
                }
                const double lgr = std::log2(static_cast<double>(minr) + 1.0);
                const double lga = std::log2(static_cast<double>(mina) + 1.0);
                const int rat_thr = std::max(
                    0, static_cast<int>(std::lround((lgr - lpr2 - slack)
                                                    * static_cast<double>(kLogScale))));
                const int alg_thr = std::max(
                    0, static_cast<int>(std::lround((lga - lpq - lpa2 - slack)
                                                    * static_cast<double>(kLogScale))));
                const size_t base = static_cast<size_t>(rvl * Du);
                for (i64 cu = 0; cu < Du; ++cu) {
                    const size_t idx = base + static_cast<size_t>(cu);
                    if (ctx.ratv[idx] < rat_thr || ctx.algv[idx] < alg_thr)
                        continue;
                    const i64 u = u_lo + cu;
                    const i64 a = u * B.a1 + v * B.a2;
                    const i64 b = u * B.b1 + v * B.b2;
                    if (a == 0 || b <= 0 || b > B_lim || a < -A_lim || a > A_lim)
                        continue;
                    const u64 ua = static_cast<u64>(iabs(a));
                    if (((ua | static_cast<u64>(b)) & 1ULL) == 0)
                        continue;
                    if (std::gcd(ua, static_cast<u64>(b)) != 1)
                        continue;
                    ctx.hotmark[idx] = 1;
                    ctx.hotid[idx] = static_cast<u32>(ctx.hot.size());
                    ctx.hot.push_back(static_cast<u32>(idx));
                }
            }

            m_stat_hot.fetch_add(ctx.hot.size(), std::memory_order_relaxed);
            if (!ctx.hot.empty()) {
                // --- проход 2: точные делящие простые для горячих позиций ---
                // Большие простые — из бакета (связные списки по горячим).
                // Малые — не перечисляем заново по тайлу (это удваивало работу
                // решета), а проверяем c1*u + c2*v = 0 (mod p) в горячей точке:
                // горячих десятки-сотни на q, малых простых тысячи.
                const size_t nh = ctx.hot.size();
                if (ctx.h_head.size() != nh)
                    ctx.h_head.assign(nh, kNone32);
                else
                    std::fill(ctx.h_head.begin(), ctx.h_head.end(), kNone32);
                if (ctx.h_cnt.size() != nh)
                    ctx.h_cnt.assign(nh, 0);
                else
                    std::fill(ctx.h_cnt.begin(), ctx.h_cnt.end(), 0);
                ctx.h_next.clear();
                ctx.h_val.clear();
                auto push_hot = [&](size_t idx, u32 val, bool is_alg) {
                    if (!ctx.hotmark[idx])
                        return;
                    const u32 h = ctx.hotid[idx];
                    if (ctx.h_cnt[h] >= (is_alg ? 160u : 96u))
                        return;
                    const u32 slot = static_cast<u32>(ctx.h_val.size());
                    ctx.h_val.push_back(val);
                    ctx.h_next.push_back(ctx.h_head[h]);
                    ctx.h_head[h] = slot;
                    ++ctx.h_cnt[h];
                };
                for (u64 e : ctx.bk_tiles[static_cast<size_t>(ch)]) {
                    const u32 off = static_cast<u32>(e);
                    const u32 val = static_cast<u32>(e >> 32);
                    const u32 tag = val >> kTagShift;
                    if (tag > 1)
                        continue;
                    push_hot(off, val, tag == 1);
                }

                for (size_t h = 0; h < nh; ++h) {
                    const size_t idx = ctx.hot[h];
                    const i64 rvl = static_cast<i64>(idx) / Du;
                    const i64 cu = static_cast<i64>(idx) % Du;
                    const i64 u = u_lo + cu;
                    const i64 v = v0 + rvl;
                    const i64 a = u * B.a1 + v * B.a2;
                    const i64 b = u * B.b1 + v * B.b2;
                    rat_hits.clear();
                    alg_hits.clear();
                    for (u32 sl = ctx.h_head[h]; sl != kNone32; sl = ctx.h_next[sl]) {
                        const u32 val = ctx.h_val[sl];
                        if ((val >> kTagShift) == 1u)
                            alg_hits.push_back(val & kIdxMask);
                        else
                            rat_hits.push_back(val & kIdxMask);
                    }
                    for (const SqHitTest &t : ctx.small_tests) {
                        const i64 val = static_cast<i64>(t.c1) * u
                                        + static_cast<i64>(t.c2) * v;
                        // |val| % p == 0 через умножение на обратную величину:
                        // q = floor(|val| * inv / 2^64) отличается от точного
                        // частного не более чем на 1, поэтому остаток равен 0
                        // или p для делящегося val.
                        const u64 sign = static_cast<u64>(val >> 63);
                        const u64 av = (static_cast<u64>(val) ^ sign) - sign;
                        const u64 q = static_cast<u64>(
                            (static_cast<unsigned __int128>(av) * t.inv) >> 64);
                        const u64 rem = av - q * static_cast<u64>(t.p);
                        if (rem == 0 || rem == static_cast<u64>(t.p)) {
                            if (t.alg())
                                alg_hits.push_back(t.index());
                            else
                                rat_hits.push_back(t.index());
                        }
                    }
                    prepare_weights(static_cast<u32>(b), ctx.weights);
                    Relation rel;
                    if (make_relation_sq(a, static_cast<u32>(b), q, s, ctx.weights,
                                         rat_hits, alg_hits, rel))
                        ctx.local.push_back(std::move(rel));
                }

                for (u32 idx : ctx.hot)
                    ctx.hotmark[idx] = 0;
            }
        }

        if (!ctx.local.empty()) {
            std::lock_guard<std::mutex> lock(m_mutex);
            for (auto &rel : ctx.local) {
                const u64 key = ab_key(rel.ab[0].first, rel.ab[0].second);
                if (!m_seen.insert(key).second)
                    continue;
                m_relations.push_back(std::move(rel));
                m_stat_accepted.fetch_add(1, std::memory_order_relaxed);
                if (m_relations.size() >= m_target) {
                    m_done.store(true, std::memory_order_relaxed);
                    break;
                }
            }
            ctx.local.clear();
        }
    }

    void sq_report(u32 q)
    {
        if (!m_status_cb)
            return;
        std::lock_guard<std::mutex> lock(m_mutex);
        const auto now = std::chrono::steady_clock::now();
        if (now - m_last_status < std::chrono::milliseconds(800))
            return;
        m_last_status = now;
        const double secs = std::chrono::duration<double>(now - m_start).count();
        const size_t have = m_relations.size();
        const double rate = (secs > 0.5) ? static_cast<double>(have) / secs : 0.0;
        m_status_cb("GNFS: special-q: " + std::to_string(have) + " / "
                    + std::to_string(m_target) + " соотношений, q=" + std::to_string(q)
                    + ", " + std::to_string(static_cast<u64>(rate)) + " строк/с, горячих "
                    + std::to_string(m_stat_hot.load()) + ", принято "
                    + std::to_string(m_stat_accepted.load()));
    }

    void worker()
    {
        const u32 A = m_params.sieve_A;
        const u32 W = 2 * A + 1;
        std::vector<u16> ratv(W), algv(W);
        std::vector<u8> hotmark(W, 0);
        std::vector<u32> hotid(W, 0);
        const u32 rat_n = static_cast<u32>(m_fb.rat.size());
        const u32 alg_n = static_cast<u32>(m_fb.alg.size());
        std::vector<u32> starts_rat(rat_n);
        std::vector<u32> starts_alg(alg_n);
        // Старты по степеням малых простых p^k: те же приёмы, что и для первых
        // степеней, только шаг p^k (см. FbPower в common.hpp).
        const size_t pp_rat_n = m_fb.pp_rat.size();
        const size_t pp_alg_n = m_fb.pp_alg.size();
        std::vector<u32> starts_pp_rat(pp_rat_n);
        std::vector<u32> starts_pp_alg(pp_alg_n);
        std::vector<u32> hot;
        std::vector<U256> weights;
        // Точные делители горячих позиций — плоские списки (односвязные в
        // общем пуле), без vector<vector<u32>> и аллокаций в цикле решета.
        std::vector<u32> h_head, h_next, h_val, h_cnt;
        std::vector<Relation> local;
        std::vector<u32> rat_hits, alg_hits;

        // --- L1-тайлинг -----------------------------------------------------
        // Полоса W может быть больше 2^20: массивы ratv/algv (4 МБ на поток)
        // не помещаются в кэш. Делим факторную базу на малые (p < kL1Size) и
        // большие простые. Большие простые делают 1-4 записи на строку —
        // просеиваем их по всей полосе сразу. Малые просеиваем по чанкам
        // шириной kL1Size: чанк ratv/algv (128 КБ) живёт в кэше, и горячие
        // позиции чанка определяются сразу после его прохода 1.
        const u32 kL1 = static_cast<u32>(kL1Size);
        const u32 num_chunks = (W + kL1 - 1) / kL1;
        std::vector<u32> sm_rat, lg_rat, sm_alg, lg_alg;
        std::vector<u32> sm_pp_rat, lg_pp_rat, sm_pp_alg, lg_pp_alg;
        std::vector<u32> proj_alg;
        sm_rat.reserve(rat_n);
        lg_rat.reserve(rat_n);
        sm_alg.reserve(alg_n);
        lg_alg.reserve(alg_n);
        sm_pp_rat.reserve(pp_rat_n);
        lg_pp_rat.reserve(pp_rat_n);
        sm_pp_alg.reserve(pp_alg_n);
        lg_pp_alg.reserve(pp_alg_n);
        for (u32 i = 0; i < rat_n; ++i) {
            if (m_fb.rat[i].p < kL1)
                sm_rat.push_back(i);
            else
                lg_rat.push_back(i);
        }
        for (u32 i = 0; i < alg_n; ++i) {
            if (m_fb.alg[i].r == kProjectiveRoot)
                proj_alg.push_back(i);
            if (m_fb.alg[i].p < kL1)
                sm_alg.push_back(i);
            else
                lg_alg.push_back(i);
        }
        for (size_t k = 0; k < pp_rat_n; ++k) {
            if (m_fb.pp_rat[k].mod < kL1)
                sm_pp_rat.push_back(static_cast<u32>(k));
            else
                lg_pp_rat.push_back(static_cast<u32>(k));
        }
        for (size_t k = 0; k < pp_alg_n; ++k) {
            if (m_fb.pp_alg[k].mod < kL1)
                sm_pp_alg.push_back(static_cast<u32>(k));
            else
                lg_pp_alg.push_back(static_cast<u32>(k));
        }
        // Курсоры малых простых: первое кратное в текущем чанке (к концу
        // чанка сдвигаются к первому кратному следующего чанка).
        std::vector<u32> cur_sm_rat(sm_rat.size()), cur_sm_alg(sm_alg.size());
        std::vector<u32> cur_sm_pp_rat(sm_pp_rat.size()), cur_sm_pp_alg(sm_pp_alg.size());
        std::vector<u32> active_proj;

        auto push_hot = [&](u32 j, u32 val, bool is_alg) {
            if (!hotmark[j])
                return;
            const u32 h = hotid[j];
            if (h_cnt[h] >= (is_alg ? 160u : 96u))
                return;
            const u32 slot = static_cast<u32>(h_val.size());
            h_val.push_back(val);
            h_next.push_back(h_head[h]);
            h_head[h] = slot;
            ++h_cnt[h];
        };

        constexpr u32 kBlock = 1024;
        // Строки b обрабатываем пачками подряд идущих значений: тогда стартовая
        // позиция решета по каждому простому обновляется прибавлением шага по
        // модулю p, без деления b % p на каждой строке. При большой ФБ именно
        // деления, а не записи в решето, были главной стоимостью прохода 1.
        // Пачка всегда дорабатывается до конца: заявленный диапазон b — это
        // сплошной префикс, поэтому last_b не оставляет пропусков и повторов.
        const bool big_fb = rat_n + alg_n >= 100000u;
        const u32 first_b = m_b_counter.load(std::memory_order_relaxed);
        const u32 rows_left = (m_max_b >= first_b) ? (m_max_b - first_b + 1) : 0;
        const u32 kClaim = big_fb ? std::min<u32>(32, std::max<u32>(1, rows_left)) : 1;
        const i64 A64 = static_cast<i64>(A);
        // Если решето давно не даёт соотношений, дальше b расти бессмысленно:
        // нормы уже слишком велики. Ограничение подбирается от размера области.
        const u32 empty_gap = m_params.max_b_gap > 0 ? m_params.max_b_gap : std::max<u32>(4096, 8 * A);
        u32 empty_streak = 0;

        // Стартовые j = a + A для строки b: a = b*m (mod p) на рациональной
        // стороне и a = b*r (mod p) для каждого корня r на алгебраической.
        auto init_starts = [&](u32 b) {
            for (u32 i = 0; i < rat_n; ++i) {
                const u32 p = m_fb.rat[i].p;
                starts_rat[i] = static_cast<u32>(
                    ((static_cast<u64>(b % p) * m_rat_m_mod[i]) + A) % p);
            }
            for (u32 i = 0; i < alg_n; ++i) {
                const u32 p = m_fb.alg[i].p;
                if (m_fb.alg[i].r == kProjectiveRoot) {
                    starts_alg[i] = 0;
                    continue;
                }
                starts_alg[i] = static_cast<u32>(
                    ((static_cast<u64>(b % p) * m_fb.alg[i].r) + A) % p);
            }
            for (size_t k = 0; k < pp_rat_n; ++k) {
                const u32 q = m_fb.pp_rat[k].mod;
                starts_pp_rat[k] = static_cast<u32>(
                    ((static_cast<u64>(b % q) * m_pp_rat_mod[k]) + A) % q);
            }
            for (size_t k = 0; k < pp_alg_n; ++k) {
                const u32 q = m_fb.pp_alg[k].mod;
                starts_pp_alg[k] = static_cast<u32>(
                    ((static_cast<u64>(b % q) * m_fb.pp_alg[k].root) + A) % q);
            }
        };

        auto bump_last_b = [&](u32 b) {
            u32 seen = m_last_b.load(std::memory_order_relaxed);
            while (b > seen
                   && !m_last_b.compare_exchange_weak(seen, b, std::memory_order_relaxed)) {
            }
        };

        while (!stop_requested()) {
            if (m_done.load(std::memory_order_relaxed))
                break;
            const u32 b0 = static_cast<u32>(m_b_counter.fetch_add(kClaim, std::memory_order_relaxed));
            if (b0 > m_max_b) {
                bump_last_b(m_max_b);
                m_done.store(true, std::memory_order_relaxed);
                break;
            }
            const u32 b_end = std::min<u32>(m_max_b, b0 + kClaim - 1);
            init_starts(b0);

            for (u32 b = b0; b <= b_end; ++b) {
                if (stop_requested())
                    break;
                if (b != b0) {
                    for (u32 i = 0; i < rat_n; ++i) {
                        u32 j = starts_rat[i] + m_rat_m_mod[i];
                        if (j >= m_fb.rat[i].p)
                            j -= m_fb.rat[i].p;
                        starts_rat[i] = j;
                    }
                    for (u32 i = 0; i < alg_n; ++i) {
                        if (m_fb.alg[i].r == kProjectiveRoot)
                            continue;
                        u32 j = starts_alg[i] + m_fb.alg[i].r;
                        if (j >= m_fb.alg[i].p)
                            j -= m_fb.alg[i].p;
                        starts_alg[i] = j;
                    }
                    for (size_t k = 0; k < pp_rat_n; ++k) {
                        u32 j = starts_pp_rat[k] + m_pp_rat_mod[k];
                        if (j >= m_fb.pp_rat[k].mod)
                            j -= m_fb.pp_rat[k].mod;
                        starts_pp_rat[k] = j;
                    }
                    for (size_t k = 0; k < pp_alg_n; ++k) {
                        u32 j = starts_pp_alg[k] + m_fb.pp_alg[k].root;
                        if (j >= m_fb.pp_alg[k].mod)
                            j -= m_fb.pp_alg[k].mod;
                        starts_pp_alg[k] = j;
                    }
                }

                // Нормы считаем в фиксированной ширине (128/256 бит). Для больших
                // b нормы выходят за 256 бит и всё равно негладкие — решето
                // останавливаем, драйвер увеличит факторные базы.
                const u32 b_bits = static_cast<u32>(std::bit_width(b));
                const bool fast_norm =
                    m_m_u128_fits
                    && (m_m_shift + static_cast<u32>(m_d) * std::max(m_a_bits, b_bits) + 2 < 254);
                if (!fast_norm) {
                    m_done.store(true, std::memory_order_relaxed);
                    break;
                }

                std::memset(ratv.data(), 0, W * sizeof(u16));
                std::memset(algv.data(), 0, W * sizeof(u16));
                prepare_weights(b, weights);

                hot.clear();
                h_head.clear();
                h_cnt.clear();
                h_val.clear();
                h_next.clear();
                local.clear();
                active_proj.clear();
                for (u32 i : proj_alg) {
                    if (b % m_fb.alg[i].p == 0)
                        active_proj.push_back(i);
                }

                // --- большие простые: проход 1 по всей полосе.
                for (u32 i : lg_rat) {
                    if ((i & 1023u) == 0 && stop_requested())
                        break;
                    const u32 p = m_fb.rat[i].p;
                    const u16 lp = m_fb.rat[i].logp;
                    for (u32 j = starts_rat[i]; j < W; j += p)
                        ratv[j] = static_cast<u16>(ratv[j] + lp);
                }
                for (u32 i : lg_alg) {
                    const u32 p = m_fb.alg[i].p;
                    const u16 lp = m_fb.alg[i].logp;
                    if (m_fb.alg[i].r == kProjectiveRoot) {
                        if (b % p == 0) {
                            for (u32 j = 0; j < W; ++j)
                                algv[j] = static_cast<u16>(algv[j] + lp);
                        }
                        continue;
                    }
                    for (u32 j = starts_alg[i]; j < W; j += p)
                        algv[j] = static_cast<u16>(algv[j] + lp);
                }
                for (u32 k : lg_pp_rat) {
                    const u32 q = m_fb.pp_rat[k].mod;
                    const u16 lp = m_fb.pp_rat[k].logp;
                    for (u32 j = starts_pp_rat[k]; j < W; j += q)
                        ratv[j] = static_cast<u16>(ratv[j] + lp);
                }
                for (u32 k : lg_pp_alg) {
                    const u32 q = m_fb.pp_alg[k].mod;
                    const u16 lp = m_fb.pp_alg[k].logp;
                    for (u32 j = starts_pp_alg[k]; j < W; j += q)
                        algv[j] = static_cast<u16>(algv[j] + lp);
                }

                // --- малые простые: курсоры на начало полосы текущей строки.
                for (size_t k = 0; k < sm_rat.size(); ++k)
                    cur_sm_rat[k] = starts_rat[sm_rat[k]];
                for (size_t k = 0; k < sm_alg.size(); ++k)
                    cur_sm_alg[k] = starts_alg[sm_alg[k]];
                for (size_t k = 0; k < sm_pp_rat.size(); ++k)
                    cur_sm_pp_rat[k] = starts_pp_rat[sm_pp_rat[k]];
                for (size_t k = 0; k < sm_pp_alg.size(); ++k)
                    cur_sm_pp_alg[k] = starts_pp_alg[sm_pp_alg[k]];

                const int rat_thr = rat_threshold(b);
                bool any_hot = false;
                size_t row_hot_total = 0;
                bool stopped = false;

                for (u32 ci = 0; ci < num_chunks; ++ci) {
                    if (stop_requested()) {
                        stopped = true;
                        break;
                    }
                    const u32 blk = ci * kL1;
                    const u32 bend = std::min<u32>(W, blk + kL1);

                    // --- проход 1 по чанку: малые простые обеих сторон и pp.
                    for (size_t k = 0; k < sm_rat.size(); ++k) {
                        const u32 i = sm_rat[k];
                        const u32 p = m_fb.rat[i].p;
                        const u16 lp = m_fb.rat[i].logp;
                        u32 j = cur_sm_rat[k];
                        for (; j < bend; j += p)
                            ratv[j] = static_cast<u16>(ratv[j] + lp);
                        cur_sm_rat[k] = j;
                    }
                    for (size_t k = 0; k < sm_alg.size(); ++k) {
                        const u32 i = sm_alg[k];
                        const u32 p = m_fb.alg[i].p;
                        const u16 lp = m_fb.alg[i].logp;
                        if (m_fb.alg[i].r == kProjectiveRoot) {
                            if (b % p == 0) {
                                for (u32 j = blk; j < bend; ++j)
                                    algv[j] = static_cast<u16>(algv[j] + lp);
                            }
                            cur_sm_alg[k] = 0;
                            continue;
                        }
                        u32 j = cur_sm_alg[k];
                        for (; j < bend; j += p)
                            algv[j] = static_cast<u16>(algv[j] + lp);
                        cur_sm_alg[k] = j;
                    }
                    for (size_t k = 0; k < sm_pp_rat.size(); ++k) {
                        const u32 idx = sm_pp_rat[k];
                        const u32 q = m_fb.pp_rat[idx].mod;
                        const u16 lp = m_fb.pp_rat[idx].logp;
                        u32 j = cur_sm_pp_rat[k];
                        for (; j < bend; j += q)
                            ratv[j] = static_cast<u16>(ratv[j] + lp);
                        cur_sm_pp_rat[k] = j;
                    }
                    for (size_t k = 0; k < sm_pp_alg.size(); ++k) {
                        const u32 idx = sm_pp_alg[k];
                        const u32 q = m_fb.pp_alg[idx].mod;
                        const u16 lp = m_fb.pp_alg[idx].logp;
                        u32 j = cur_sm_pp_alg[k];
                        for (; j < bend; j += q)
                            algv[j] = static_cast<u16>(algv[j] + lp);
                        cur_sm_pp_alg[k] = j;
                    }

                    // --- горячие позиции чанка (порог по логам).
                    const size_t chunk_hot_begin = hot.size();
                    for (u32 sb = blk; sb < bend; sb += kBlock) {
                        const u32 se = std::min<u32>(bend, sb + kBlock);
                        const i64 a0 = static_cast<i64>(sb) - A64;
                        const i64 a1 = static_cast<i64>(se - 1) - A64;
                        int alg_thr = std::min(alg_threshold(a0, b), alg_threshold(a1, b));
                        alg_thr = std::min(alg_thr, alg_threshold((a0 + a1) / 2, b));
                        for (u32 j = sb; j < se; ++j) {
                            if (ratv[j] < rat_thr || algv[j] < alg_thr)
                                continue;
                            const i64 a = static_cast<i64>(j) - A64;
                            if (a == 0)
                                continue;
                            const u64 ua = static_cast<u64>(a < 0 ? -a : a);
                            if (((ua | b) & 1ULL) == 0)
                                continue;
                            if (std::gcd(ua, static_cast<u64>(b)) != 1)
                                continue;
                            hotmark[j] = 1;
                            hotid[j] = static_cast<u32>(hot.size());
                            hot.push_back(j);
                        }
                    }
                    if (hot.size() == chunk_hot_begin)
                        continue;

                    any_hot = true;
                    row_hot_total += hot.size() - chunk_hot_begin;
                }
                if (stopped)
                    break;

                if (!hot.empty()) {
                    h_head.assign(hot.size(), kNone32);
                    h_cnt.assign(hot.size(), 0);
                    // --- проход 2: один обход полосы на строку. Горячие
                    // позиции разрежены, и отдельный проход по ним дешевле
                    // повторного обхода чанков с пересчётом курсоров; сами
                    // ratv/algv при этом уже не нужны — только hotmark.
                    for (u32 i = 0; i < rat_n; ++i) {
                        if ((i & 1023u) == 0 && stop_requested()) {
                            stopped = true;
                            break;
                        }
                        const u32 p = m_fb.rat[i].p;
                        for (u32 j = starts_rat[i]; j < W; j += p) {
                            if (hotmark[j])
                                push_hot(j, i, false);
                        }
                    }
                    if (!stopped) {
                        for (u32 i = 0; i < alg_n; ++i) {
                            if ((i & 1023u) == 0 && stop_requested()) {
                                stopped = true;
                                break;
                            }
                            if (m_fb.alg[i].r == kProjectiveRoot)
                                continue;
                            const u32 p = m_fb.alg[i].p;
                            for (u32 j = starts_alg[i]; j < W; j += p) {
                                if (hotmark[j])
                                    push_hot(j, 0x80000000u | i, true);
                            }
                        }
                    }
                    if (!stopped) {
                        for (u32 i : active_proj) {
                            for (u32 j : hot)
                                push_hot(j, 0x80000000u | i, true);
                        }
                    }
                    if (!stopped) {
                        const size_t nh = hot.size();
                        for (size_t h = 0; h < nh; ++h) {
                            const i64 a = static_cast<i64>(hot[h]) - A64;
                            rat_hits.clear();
                            alg_hits.clear();
                            for (u32 sl = h_head[h]; sl != kNone32; sl = h_next[sl]) {
                                const u32 e = h_val[sl];
                                if (e & 0x80000000u)
                                    alg_hits.push_back(e & 0x7FFFFFFFu);
                                else
                                    rat_hits.push_back(e);
                            }
                            Relation rel;
                            if (make_relation(a, b, weights, rat_hits, alg_hits, rel))
                                local.push_back(std::move(rel));
                        }
                        for (u32 j : hot)
                            hotmark[j] = 0;
                    }
                }
                if (stopped)
                    break;

                if (row_hot_total)
                    m_stat_hot.fetch_add(row_hot_total, std::memory_order_relaxed);

                if (!local.empty()) {
                    std::lock_guard<std::mutex> lock(m_mutex);
                    for (auto &rel : local) {
                        const u64 key = ab_key(rel.ab[0].first, rel.ab[0].second);
                        if (!m_seen.insert(key).second)
                            continue;
                        m_relations.push_back(std::move(rel));
                        m_stat_accepted.fetch_add(1, std::memory_order_relaxed);
                        if (m_relations.size() >= m_target) {
                            m_done.store(true, std::memory_order_relaxed);
                            break;
                        }
                    }
                }

                if (!any_hot) {
                    if (++empty_streak > empty_gap) {
                        m_done.store(true, std::memory_order_relaxed);
                        break;
                    }
                    continue;
                }
                if (local.empty()) {
                    if (++empty_streak > empty_gap) {
                        m_done.store(true, std::memory_order_relaxed);
                        break;
                    }
                } else {
                    empty_streak = 0;
                }

                report_status(b);
            }
            bump_last_b(b_end);
        }
    }
};

} // namespace bignum::gnfs
