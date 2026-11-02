// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"windows-three", {257, 2}, UINT64_C(14200105786371918244)},
    {"rchunks-alternating", {257, 7}, UINT64_C(13040339298459270120)},
    {"reverse-exact", {257, 9}, UINT64_C(4122794716892567273)},
    {"", {0, 0}, 231},
    {"", {7, 11}, 7},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
