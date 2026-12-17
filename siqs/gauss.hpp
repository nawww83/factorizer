#pragma once

// ---------------------------------------------------------------------------
// siqs/gauss.hpp — накопление строк матрицы GF(2) и проверка готовности.
//
// Строки — полные соотношения; статистика по вхождениям простых позволяет
// не запускать линейную алгебру, пока строк недостаточно для зависимости.
// Само решение вынесено в siqs/la.hpp (блочный Ланцош + плотный фолбэк).
// ---------------------------------------------------------------------------

#include "common.hpp"
#include "relation.hpp"
#include "la.hpp"

namespace bignum::siqs_xor {

class MarkowitzGaussianGF2
{
public:
    std::vector<FullRelation> relations;
    std::unordered_map<u32, u32> col_freq;
    u32 multi_hit_primes = 0;
    u32 singleton_primes = 0;
    size_t last_check_count = 0;
    std::function<void(const std::string &)> status_cb;
    // Прогресс исключения (0..1 внутри фазы плотного решателя), вызывается из
    // основного потока.
    std::function<void(double, const std::string &)> progress_cb;

    void add_relation(FullRelation &&rel)
    {
        for (const auto &fe : rel.exps)
        {
            if (fe.cnt & 1)
            {
                const u32 prev = col_freq[fe.idx]++;
                if (prev == 0)
                    ++singleton_primes;
                else if (prev == 1)
                {
                    --singleton_primes;
                    ++multi_hit_primes;
                }
            }
        }
        relations.push_back(std::move(rel));
    }

    bool ready_to_check_rank() const
    {
        const size_t n_rels = relations.size();
        if (n_rels < last_check_count || n_rels - last_check_count < 500)
            return false;
        const size_t total_active = static_cast<size_t>(multi_hit_primes) + singleton_primes;
        // Нужен положительный избыток строк над активными столбцами. Прежнее
        // условие (n_rels + 120 >= total_active) разрешало запуск при дефиците
        // до 120 столбцов: исключение заведомо не давало зависимости, а
        // last_check_count откладывал следующую попытку на 500 соотношений —
        // на 160 битах это ~0.25 с впустую.
        const size_t margin = std::max<size_t>(40, total_active / 50);
        return n_rels >= total_active + margin;
    }

    std::vector<std::vector<u32>> solve_matrix(u32 num_primes, unsigned threads)
    {
        last_check_count = relations.size();
        return solve_siqs_linear_system(relations, num_primes, threads, status_cb,
                                        progress_cb);
    }
};

} // namespace bignum::siqs_xor
