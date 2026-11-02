#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"shared-dense", {
        {{0, 0}, 0ULL},
        {{1, 0}, 14946087381873537917ULL},
        {{16, 0}, 13761164713912869001ULL},
        {{128, 0}, 16965677425659456797ULL},
    }},
    {"consuming-dense", {
        {{0, 1}, 0ULL},
        {{1, 1}, 14946087381873537917ULL},
        {{16, 1}, 13761164713912869001ULL},
        {{128, 1}, 16965677425659456797ULL},
    }},
    {"shared-sparse", {
        {{0, 2}, 0ULL},
        {{1, 2}, 14946087381873537917ULL},
        {{16, 2}, 8505867101593167495ULL},
        {{128, 2}, 13097124178704871948ULL},
    }},
    {"consuming-sparse", {
        {{0, 3}, 0ULL},
        {{1, 3}, 14946087381873537917ULL},
        {{16, 3}, 8505867101593167495ULL},
        {{128, 3}, 13097124178704871948ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
