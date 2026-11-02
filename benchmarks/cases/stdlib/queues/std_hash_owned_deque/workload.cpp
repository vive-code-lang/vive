#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"grow", {
        {{0, 0}, 0ULL},
        {{1, 0}, 1091987ULL},
        {{16, 0}, 11439896753736830164ULL},
        {{128, 0}, 11058778779362351520ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
