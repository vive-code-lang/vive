#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"keep", {
        {{0, 0}, 8301448ULL},
        {{1, 0}, 8338507ULL},
        {{16, 0}, 8894392ULL},
        {{128, 0}, 13045000ULL},
    }},
    {"clear", {
        {{0, 1}, 8301448ULL},
        {{1, 1}, 8337385ULL},
        {{16, 1}, 8876440ULL},
        {{128, 1}, 12901384ULL},
    }},
    {"clear-refill", {
        {{0, 2}, 8301448ULL},
        {{1, 2}, 8337418ULL},
        {{16, 2}, 8876968ULL},
        {{128, 2}, 12905608ULL},
    }},
    {"sparse-clear-refill", {
        {{0, 3}, 8301448ULL},
        {{1, 3}, 8301448ULL},
        {{16, 3}, 8337418ULL},
        {{128, 3}, 8589208ULL},
    }},
    {"empty-reserved-clear", {
        {{0, 4}, 8301448ULL},
        {{1, 4}, 8301448ULL},
        {{16, 4}, 8301448ULL},
        {{128, 4}, 8301448ULL},
    }},
    {"empty-reserved-drop-4096", {
        {{0, 4}, 8301448ULL},
        {{1, 4}, 8301448ULL},
        {{4096, 4}, 8301448ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
