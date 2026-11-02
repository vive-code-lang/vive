#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"ordered-hit-heavy", {
        {{0, 0}, 0ULL},
        {{1, 0}, 1284021ULL},
        {{16, 0}, 11484025099882888812ULL},
        {{128, 0}, 4887223144077293408ULL},
    }},
    {"permuted-hit-heavy", {
        {{0, 1}, 0ULL},
        {{1, 1}, 1284021ULL},
        {{16, 1}, 13426948504364810348ULL},
        {{128, 1}, 1388860837115299680ULL},
    }},
    {"ordered-miss-heavy", {
        {{0, 2}, 0ULL},
        {{1, 2}, 1284021ULL},
        {{16, 2}, 6158663344822369124ULL},
        {{128, 2}, 13076222491703268128ULL},
    }},
    {"permuted-miss-heavy", {
        {{0, 3}, 0ULL},
        {{1, 3}, 1284021ULL},
        {{16, 3}, 18349251879311203428ULL},
        {{128, 3}, 9020277031853579040ULL},
    }},
    {"4096", {
        {{16, 3}, 18349251879311203428ULL},
        {{4096, 3}, 15815578182977152000ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
