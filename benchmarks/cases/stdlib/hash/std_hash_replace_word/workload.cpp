#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"build", {
        {{0, 0}, 231ULL},
        {{1, 0}, 232ULL},
        {{16, 0}, 247ULL},
        {{128, 0}, 359ULL},
    }},
    {"ordered-hits", {
        {{0, 1}, 231ULL},
        {{1, 1}, 7657ULL},
        {{16, 1}, 13412264226564317191ULL},
        {{128, 1}, 16172668645178112487ULL},
    }},
    {"permuted-hits", {
        {{0, 2}, 231ULL},
        {{1, 2}, 7657ULL},
        {{16, 2}, 13412264226564317191ULL},
        {{128, 2}, 16172668645178112487ULL},
    }},
    {"misses", {
        {{0, 3}, 231ULL},
        {{1, 3}, 7625ULL},
        {{16, 3}, 1792694543810490119ULL},
        {{128, 3}, 16756674351598105063ULL},
    }},
    {"mixed", {
        {{0, 4}, 231ULL},
        {{1, 4}, 7657ULL},
        {{16, 4}, 8187550510501382151ULL},
        {{128, 4}, 17274947876173380071ULL},
    }},
    {"hot-key", {
        {{0, 5}, 231ULL},
        {{1, 5}, 7657ULL},
        {{16, 5}, 13412264226564317191ULL},
        {{128, 5}, 16172668645178112487ULL},
    }},
    {"growth-misses", {
        {{0, 6}, 231ULL},
        {{1, 6}, 7625ULL},
        {{16, 6}, 1792694543810490119ULL},
        {{128, 6}, 16756674351598105063ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
