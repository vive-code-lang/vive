#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"straight-alternating", {256, 0}, UINT64_C(1543053667047740695)},
    {"wrapped-alternating", {256, 1}, UINT64_C(952817717631298839)},
    {"wrapped-front", {256, 2}, UINT64_C(6531347691181349719)},
    {"wrapped-back", {256, 3}, UINT64_C(18400035847084459799)},
    {"partial-drop", {256, 4}, UINT64_C(13460283521772771424)},
    {"partial-finish", {256, 5}, UINT64_C(2166245438332197239)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
