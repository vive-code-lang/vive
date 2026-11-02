// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"contains-tail", {257, 1}, 14},
    {"prefix", {257, 2}, 14},
    {"suffix", {257, 3}, 14},
    {"prefix-last-miss", {257, 4}, 13},
    {"strip-prefix", {257, 5}, 226},
    {"sorted", {257, 6}, 14},
    {"sorted-last-miss", {257, 7}, 13},
    {"", {0, 0}, 7},
    {"", {7, 7}, 13},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
