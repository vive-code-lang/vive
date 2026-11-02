#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"shared-dense", {
        {{0, 0}, 0ULL},
        {{1, 0}, 5984663033932834216ULL},
        {{16, 0}, 12195650787101708072ULL},
        {{128, 0}, 6015584892158825231ULL},
    }},
    {"consuming-dense", {
        {{0, 1}, 0ULL},
        {{1, 1}, 5984663033932834216ULL},
        {{16, 1}, 12195650787101708072ULL},
        {{128, 1}, 6015584892158825231ULL},
    }},
    {"shared-sparse", {
        {{0, 2}, 0ULL},
        {{1, 2}, 5984663033932834216ULL},
        {{16, 2}, 10814586614382206216ULL},
        {{128, 2}, 14313653329889902959ULL},
    }},
    {"consuming-sparse", {
        {{0, 3}, 0ULL},
        {{1, 3}, 5984663033932834216ULL},
        {{16, 3}, 10814586614382206216ULL},
        {{128, 3}, 14313653329889902959ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
