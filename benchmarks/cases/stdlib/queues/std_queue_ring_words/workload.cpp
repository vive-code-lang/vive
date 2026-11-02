#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"straight-alternating", {256, 0}, UINT64_C(9625090062954035105)},
    {"wrapped-alternating", {256, 1}, UINT64_C(15547593153038885121)},
    {"wrapped-front", {256, 2}, UINT64_C(7915814954028478849)},
    {"wrapped-back", {256, 3}, UINT64_C(16792573157311951809)},
    {"partial-drop", {256, 4}, UINT64_C(2987815681227309424)},
    {"partial-finish", {256, 5}, UINT64_C(17321513237636660577)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
