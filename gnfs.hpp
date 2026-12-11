#pragma once

// Публичный вход в GNFS-реализацию.
//
// Модули:
//   gnfs/common.hpp   — 64-битная модулярка, корни полинома по модулю p,
//                       параметры под разрядность, выбор base-m полинома,
//                       построение факторных баз (RFB/AFB/QCB);
//   gnfs/relation.hpp — представление соотношения и склейка строк;
//   gnfs/sieve.hpp    — линейное решето по (a,b) с 2 большими простыми на сторону;
//   gnfs/filter.hpp   — фильтрация больших простых (склейка строк по LP);
//   gnfs/la.hpp       — линейная алгебра над GF(2);
//   gnfs/sqrt.hpp     — извлечение рационального X и алгебраического Y;
//   gnfs/driver.hpp   — весь конвейер.

#include "gnfs/common.hpp"
#include "gnfs/driver.hpp"
#include "gnfs/filter.hpp"
#include "gnfs/la.hpp"
#include "gnfs/relation.hpp"
#include "gnfs/sieve.hpp"
#include "gnfs/sqrt.hpp"

namespace bignum::gnfs {

// Универсальная точка входа: подбирает параметры по разрядности N.
template <typename T>
inline std::optional<T> factor(const T &n, std::function<void(const std::string &)> status_cb,
                               bool force = false)
{
    const u32 bits = n.bit_width();
    if (bits < 80 || bits > 1024)
        return std::nullopt;
    if (!force && bits < 100)
        return std::nullopt;
    GnfsParams params = choose_params(bits);
    return gnfs_factor<T>(n, bits, params, status_cb);
}

} // namespace bignum::gnfs
