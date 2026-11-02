#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"grow", {
        {{1, 0}, 1185921ULL},
        {{16, 0}, 3147627686410559072ULL},
        {{128, 0}, 7675247071444166848ULL},
    }},
    {"reserved", {
        {{1, 1}, 1185921ULL},
        {{16, 1}, 3147627686410559072ULL},
        {{128, 1}, 7675247071444166848ULL},
    }},
    {"4096", {
        {{16, 1}, 3147627686410559072ULL},
        {{4096, 1}, 1587124248032892928ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
