#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static constexpr hash_bench::Observation<2> empty{{0, 0}, 0ULL};
static constexpr hash_bench::Observation<2> singleton{{1, 0}, 1185921ULL};

static const hash_bench::Scenario<2> histories[] = {
    {"grow", {
        empty, singleton,
        {{16, 0}, 10546273240672305248ULL},
        {{128, 0}, 9227265830445252800ULL},
    }},
    {"empty", {empty}},
    {"singleton", {singleton}},
    {"reserved", {
        {{0, 1}, 0ULL},
        {{1, 1}, 1185921ULL},
        {{16, 1}, 10546273240672305248ULL},
        {{128, 1}, 9227265830445252800ULL},
    }},
    {"grow-after-power-of-two", {
        {{127, 0}, 6539026009122691263ULL},
        {{128, 0}, 9227265830445252800ULL},
        {{129, 0}, 1540027602102078801ULL},
    }},
    {"4096", {
        {{16, 0}, 10546273240672305248ULL},
        {{4096, 0}, 13105239312514144256ULL},
    }},
    {"reserved-4096", {
        {{16, 1}, 10546273240672305248ULL},
        {{4096, 1}, 13105239312514144256ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
