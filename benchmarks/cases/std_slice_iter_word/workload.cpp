// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"forward", {257, 1}, UINT64_C(2976353630126465512)},
    {"reverse", {257, 2}, UINT64_C(12566643917815022056)},
    {"alternating", {257, 3}, UINT64_C(10943660200531911144)},
    {"nth", {257, 4}, UINT64_C(2299415812727911495)},
    {"nth-back", {257, 5}, UINT64_C(9932760792207)},
    {"", {0, 0}, 7},
    {"", {7, 7}, 231},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
