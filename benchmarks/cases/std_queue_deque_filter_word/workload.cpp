#include "region.hpp"

namespace {
constexpr queue_bench::History<6> histories[] = {
    {"keep-all", {256, 256, 85, 256, 0, 0}, UINT64_C(17974128649123339211)},
    {"remove-all", {256, 256, 85, 256, 1, 0}, UINT64_C(14439709985814766539)},
    {"alternating", {256, 256, 85, 256, 2, 0}, UINT64_C(2673305679259587147)},
    {"early-close", {256, 256, 85, 64, 2, 0}, UINT64_C(14263400314387480715)},
    {"mutate", {256, 256, 85, 256, 2, 1}, UINT64_C(6857572725266504139)},
    {"replace", {256, 256, 85, 256, 2, 2}, UINT64_C(6857572725266504139)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise_region(symbol, settings, histories);
}
