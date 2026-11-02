// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"single-separator", {257, 2}, 260264},
    {"alternating", {257, 5}, UINT64_C(12222775262921422728)},
    {"reverse-bounded", {257, 7}, 282516093},
    {"", {0, 0}, 231},
    {"", {7, 7}, 258100},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
