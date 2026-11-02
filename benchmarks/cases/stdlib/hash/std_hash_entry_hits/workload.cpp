#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"ordered-grow", {
        {{0, 0}, 0ULL},
        {{1, 0}, 116338948234ULL},
        {{16, 0}, 2923067227133614016ULL},
        {{128, 0}, 10514969203983882752ULL},
    }},
    {"permuted-grow", {
        {{0, 1}, 0ULL},
        {{1, 1}, 116338948234ULL},
        {{16, 1}, 13024131424634362816ULL},
        {{128, 1}, 18050209858390637056ULL},
    }},
    {"ordered-reserved", {
        {{0, 2}, 0ULL},
        {{1, 2}, 116338948234ULL},
        {{16, 2}, 2923067227133614016ULL},
        {{128, 2}, 10514969203983882752ULL},
    }},
    {"permuted-reserved", {
        {{0, 3}, 0ULL},
        {{1, 3}, 116338948234ULL},
        {{16, 3}, 13024131424634362816ULL},
        {{128, 3}, 18050209858390637056ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
