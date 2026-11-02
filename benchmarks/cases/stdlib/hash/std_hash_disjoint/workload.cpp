#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<4> histories[] = {
    {"all-hits", {
        {{0, 0, 0, 0}, 256ULL},
        {{1, 0, 2, 240}, 257ULL},
        {{16, 0, 8, 1985229328}, 511ULL},
    }},
    {"mixed", {
        {{0, 0, 0, 0}, 256ULL},
        {{1, 1, 2, 240}, 257ULL},
        {{8, 1, 4, 62081}, 261ULL},
    }},
    {"repeated-misses", {
        {{0, 0, 0, 0}, 256ULL},
        {{1, 0, 2, 240}, 257ULL},
        {{8, 0, 4, 12799}, 268ULL},
    }},
    {"repeated-hit-refusal", {
        {{0, 0, 0, 0}, 256ULL},
        {{1, 1, 2, 240}, 257ULL},
        {{8, 1, 4, 29266}, 0ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
