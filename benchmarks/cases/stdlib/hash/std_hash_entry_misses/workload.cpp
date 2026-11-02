#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"ordered-grow", {
        {{0, 0}, 0ULL},
        {{1, 0}, 116338948234ULL},
        {{16, 0}, 16014619962640576584ULL},
        {{128, 0}, 8789534588547823168ULL},
    }},
    {"permuted-grow", {
        {{0, 1}, 0ULL},
        {{1, 1}, 116338948234ULL},
        {{16, 1}, 14790001395845159496ULL},
        {{128, 1}, 3627930975851726400ULL},
    }},
    {"ordered-reserved", {
        {{0, 2}, 0ULL},
        {{1, 2}, 116338948234ULL},
        {{16, 2}, 16014619962640576584ULL},
        {{128, 2}, 8789534588547823168ULL},
    }},
    {"permuted-reserved", {
        {{0, 3}, 0ULL},
        {{1, 3}, 116338948234ULL},
        {{16, 3}, 14790001395845159496ULL},
        {{128, 3}, 3627930975851726400ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
