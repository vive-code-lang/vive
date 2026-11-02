#include "lifecycle.hpp"

namespace {
constexpr queue_bench::History<2> histories[] = {
    {"build-drop", {256, 0}, UINT64_C(10397195603514131591)},
    {"opposite", {256, 1}, UINT64_C(10397195603514131591)},
    {"same", {256, 2}, UINT64_C(10397195603514131591)},
    {"remove-front", {256, 3}, UINT64_C(5301728066336493511)},
    {"remove-back", {256, 4}, UINT64_C(3302102069750520103)},
    {"remove-alternating", {256, 5}, UINT64_C(16311692645923551943)},
    {"remove-ends", {256, 6}, UINT64_C(10397195603514131591)},
    {"refused", {256, 7}, UINT64_C(10397195603514131591)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return queue_bench::exercise(symbol, settings, histories);
}
