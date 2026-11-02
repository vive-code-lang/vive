#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"equal-halves", {512, 0}, UINT64_C(2708885118646512880)},
    {"small-donor", {512, 1}, UINT64_C(2708885118646512880)},
    {"small-receiver", {512, 2}, UINT64_C(2708885118646512880)},
    {"reserved-small-receiver", {512, 3}, UINT64_C(2708885118646512880)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
