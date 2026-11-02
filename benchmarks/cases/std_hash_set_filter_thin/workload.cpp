#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<4> histories[] = {
    {"retain-dense-even", {
        {{0, 0, 2, 0}, 0ULL},
        {{7, 7, 2, 0}, 540ULL},
        {{128, 128, 2, 0}, 139328ULL},
    }},
    {"retain-sparse-even", {
        {{0, 0, 2, 0}, 0ULL},
        {{7, 56, 2, 0}, 540ULL},
        {{128, 1024, 2, 0}, 139328ULL},
    }},
    {"retain-empty-reserved", {
        {{0, 0, 2, 0}, 0ULL},
        {{0, 32768, 2, 0}, 0ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
