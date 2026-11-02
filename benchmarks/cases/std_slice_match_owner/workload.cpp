// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"contains-tail", {257, 1}, 14},
    {"prefix-last-miss", {257, 4}, 13},
    {"sorted", {257, 6}, 14},
    {"", {0, 0}, 7},
    {"", {7, 7}, 13},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
