#include "interval.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<2> histories[] = {
    {"empty-bracket", {
        {{0, 0}, 8301448ULL},
        {{1, 0}, 8338507ULL},
        {{64, 0}, 10673224ULL},
        {{128, 0}, 13045000ULL},
    }},
    {"dense", {
        {{0, 1}, 8301448ULL},
        {{1, 1}, 8337385ULL},
        {{64, 1}, 10601416ULL},
        {{128, 1}, 12901384ULL},
    }},
    {"sparse", {
        {{0, 3}, 8301448ULL},
        {{1, 3}, 8301448ULL},
        {{64, 3}, 8445328ULL},
        {{128, 3}, 8589208ULL},
    }},
    {"empty-reserved", {
        {{0, 4}, 8301448ULL},
        {{1, 4}, 8301448ULL},
        {{64, 4}, 8301448ULL},
        {{4096, 4}, 8301448ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    hash_bench::ClearInterval interval(symbol);
    return hash_bench::exercise(symbol, settings, histories, [&](const auto &s, auto operation) {
        return interval.measure(s, operation);
    });
}
