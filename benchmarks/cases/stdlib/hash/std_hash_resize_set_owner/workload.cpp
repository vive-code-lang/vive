#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"initial-reserve", {
        {{0, 0}, 251592ULL},
        {{1, 0}, 252682ULL},
        {{16, 0}, 269032ULL},
        {{128, 0}, 391112ULL},
    }},
    {"late-reserve", {
        {{0, 1}, 251592ULL},
        {{1, 1}, 252682ULL},
        {{16, 1}, 269032ULL},
        {{128, 1}, 391112ULL},
    }},
    {"reserve-with-holes", {
        {{0, 2}, 251592ULL},
        {{1, 2}, 251592ULL},
        {{16, 2}, 260312ULL},
        {{128, 2}, 321352ULL},
    }},
    {"shrink-to-fit", {
        {{0, 3}, 251592ULL},
        {{1, 3}, 251592ULL},
        {{16, 3}, 260312ULL},
        {{128, 3}, 321352ULL},
    }},
    {"shrink-to", {
        {{0, 4}, 251592ULL},
        {{1, 4}, 251592ULL},
        {{16, 4}, 260312ULL},
        {{128, 4}, 321352ULL},
    }},
    {"reserve-zero", {
        {{0, 5}, 251592ULL},
        {{1, 5}, 252682ULL},
        {{16, 5}, 269032ULL},
        {{128, 5}, 391112ULL},
    }},
    {"shrink-noop", {
        {{0, 6}, 251592ULL},
        {{1, 6}, 252682ULL},
        {{16, 6}, 269032ULL},
        {{128, 6}, 391112ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
