#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"keep", {
        {{0, 0}, 273948840ULL},
        {{1, 0}, 275134762ULL},
        {{16, 0}, 292923592ULL},
        {{128, 0}, 425746856ULL},
    }},
    {"close-unread", {
        {{0, 1}, 273948840ULL},
        {{1, 1}, 275134761ULL},
        {{16, 1}, 292923576ULL},
        {{128, 1}, 425746728ULL},
    }},
    {"full", {
        {{0, 2}, 273948840ULL},
        {{1, 2}, 275170698ULL},
        {{16, 2}, 293502528ULL},
        {{128, 2}, 430614888ULL},
    }},
    {"first-16", {
        {{0, 3}, 273948840ULL},
        {{1, 3}, 275170698ULL},
        {{16, 3}, 293498568ULL},
        {{128, 3}, 426321720ULL},
    }},
    {"half", {
        {{0, 4}, 273948840ULL},
        {{1, 4}, 275134761ULL},
        {{16, 4}, 293211072ULL},
        {{128, 4}, 428046696ULL},
    }},
    {"holes-refill", {
        {{0, 5}, 273948840ULL},
        {{1, 5}, 273948840ULL},
        {{16, 5}, 283725824ULL},
        {{128, 5}, 352282984ULL},
    }},
    {"empty-reserved", {
        {{0, 6}, 273948840ULL},
        {{1, 6}, 273948840ULL},
        {{16, 6}, 273948840ULL},
        {{128, 6}, 273948840ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
