// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"nearly-ordered", {512, 16, 1, 4}, UINT64_C(8284494675834647527)},
    {"mixed", {512, 16, 1, 3}, UINT64_C(5794544966455631134)},
    {"repeated-prefix", {512, 384, 0, 2}, UINT64_C(14718305558616269093)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
