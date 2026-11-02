#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"shared-dense", {
        {{0, 0}, 0ULL},
        {{1, 0}, 15423090932267748058ULL},
        {{16, 0}, 3303876818356069005ULL},
        {{128, 0}, 13993874918916595775ULL},
    }},
    {"consume-dense", {
        {{0, 1}, 0ULL},
        {{1, 1}, 15423090932267748058ULL},
        {{16, 1}, 3303876818356069005ULL},
        {{128, 1}, 13993874918916595775ULL},
    }},
    {"shared-sparse", {
        {{0, 2}, 0ULL},
        {{1, 2}, 15423090932267748058ULL},
        {{16, 2}, 3303876818356069005ULL},
        {{128, 2}, 13993874918916595775ULL},
    }},
    {"consume-sparse", {
        {{0, 3}, 0ULL},
        {{1, 3}, 15423090932267748058ULL},
        {{16, 3}, 3303876818356069005ULL},
        {{128, 3}, 13993874918916595775ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
