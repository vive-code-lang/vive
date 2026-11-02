#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"swap-sparse", {
        {{0, 0}, 0ULL},
        {{1, 0}, 2571ULL},
        {{2, 0}, 3085ULL},
        {{85, 0}, 52554534466ULL},
        {{36, 0}, 1127204ULL},
    }},
    {"swap-dense", {
        {{0, 0}, 0ULL},
        {{1, 0}, 2571ULL},
        {{2, 0}, 3085ULL},
        {{85, 0}, 52554534466ULL},
        {{255, 0}, 7247057872302707082ULL},
    }},
    {"replace-sparse", {
        {{0, 1}, 0ULL},
        {{1, 1}, 2571ULL},
        {{2, 1}, 3085ULL},
        {{85, 1}, 392861174930ULL},
        {{36, 1}, 6081650ULL},
    }},
    {"replace-dense", {
        {{0, 1}, 0ULL},
        {{1, 1}, 2571ULL},
        {{2, 1}, 3085ULL},
        {{85, 1}, 392861174930ULL},
        {{255, 1}, 16595531029847511258ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
