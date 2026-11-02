#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"union-high-overlap", {
        {{0, 0}, 0ULL},
        {{1, 0}, 100981ULL},
        {{16, 0}, 44516094ULL},
        {{128, 0}, 2894313984ULL},
    }},
    {"intersection-high-overlap", {
        {{0, 1}, 0ULL},
        {{1, 1}, 100981ULL},
        {{16, 1}, 34641038ULL},
        {{128, 1}, 2248549888ULL},
    }},
    {"difference-high-overlap", {
        {{0, 2}, 0ULL},
        {{1, 2}, 0ULL},
        {{16, 2}, 485630ULL},
        {{128, 2}, 35109376ULL},
    }},
    {"symmetric-difference-high-overlap", {
        {{0, 3}, 0ULL},
        {{1, 3}, 0ULL},
        {{16, 3}, 9875056ULL},
        {{128, 3}, 645764096ULL},
    }},
    {"union-low-overlap", {
        {{0, 4}, 0ULL},
        {{1, 4}, 485630ULL},
        {{16, 4}, 124374654ULL},
        {{128, 4}, 8060330496ULL},
    }},
    {"intersection-low-overlap", {
        {{0, 5}, 0ULL},
        {{1, 5}, 0ULL},
        {{16, 5}, 8309006ULL},
        {{128, 5}, 535805440ULL},
    }},
    {"difference-low-overlap", {
        {{0, 6}, 0ULL},
        {{1, 6}, 100981ULL},
        {{16, 6}, 26817662ULL},
        {{128, 6}, 1747853824ULL},
    }},
    {"symmetric-difference-low-overlap", {
        {{0, 7}, 0ULL},
        {{1, 7}, 485630ULL},
        {{16, 7}, 116065648ULL},
        {{128, 7}, 7524525056ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
