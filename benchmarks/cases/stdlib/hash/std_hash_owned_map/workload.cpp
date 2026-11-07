#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static constexpr hash_bench::Observation<2> empty{{0, 0}, 0ULL};
static constexpr hash_bench::Observation<2> singleton{{1, 0}, 2279031ULL};

static const hash_bench::Scenario<2> histories[] = {
    {"grow", {
        empty, singleton,
        {{16, 0}, 7333014977939368728ULL},
        {{128, 0}, 13860167572339928768ULL},
    }},
    {"empty", {empty}},
    {"singleton", {singleton}},
    {"reserved", {
        {{0, 1}, 0ULL},
        {{1, 1}, 2279031ULL},
        {{16, 1}, 7333014977939368728ULL},
        {{128, 1}, 13860167572339928768ULL},
    }},
    {"4096", {
        {{16, 1}, 7333014977939368728ULL},
        {{4096, 1}, 13728696757744818176ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
