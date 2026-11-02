#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<4> histories[] = {
    {"dispersed", {
        {{3, 0, 0, 0}, 0, false},
        {{0, 0, 0, 11}, 7ULL},
        {{0, 1, 1, 17}, 8344007ULL},
        {{0, 32, 3, 17}, 15626039479289229143ULL},
    }},
    {"single-digest", {
        {{3, 0, 0, 0}, 0, false},
        {{1, 0, 0, 11}, 7ULL},
        {{1, 1, 1, 17}, 8344007ULL},
        {{1, 32, 3, 17}, 15626039479289229143ULL},
    }},
    {"four-digests", {
        {{3, 0, 0, 0}, 0, false},
        {{2, 0, 0, 11}, 7ULL},
        {{2, 1, 1, 17}, 8344007ULL},
        {{2, 32, 3, 17}, 15626039479289229143ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
