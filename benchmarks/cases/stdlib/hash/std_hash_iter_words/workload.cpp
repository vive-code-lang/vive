#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"shared-dense", {
        {{0, 0}, 0ULL},
        {{1, 0}, 5942271940971481024ULL},
        {{16, 0}, 3561357959029446926ULL},
        {{128, 0}, 4857293673951479109ULL},
    }},
    {"consume-dense", {
        {{0, 1}, 0ULL},
        {{1, 1}, 5942271940971481024ULL},
        {{16, 1}, 3561357959029446926ULL},
        {{128, 1}, 4857293673951479109ULL},
    }},
    {"shared-sparse", {
        {{0, 2}, 0ULL},
        {{1, 2}, 5942271940971481024ULL},
        {{16, 2}, 3561357959029446926ULL},
        {{128, 2}, 4857293673951479109ULL},
    }},
    {"consume-sparse", {
        {{0, 3}, 0ULL},
        {{1, 3}, 5942271940971481024ULL},
        {{16, 3}, 3561357959029446926ULL},
        {{128, 3}, 4857293673951479109ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
