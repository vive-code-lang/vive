// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"unique", {513, 2}, 268968},
    {"repeated", {513, 3}, UINT64_C(1712147277138989608)},
    {"", {0, 2}, 7623},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
