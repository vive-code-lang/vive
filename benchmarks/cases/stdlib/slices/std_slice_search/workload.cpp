// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"ordered", {512, 0}, UINT64_C(5944305613556891904)},
    {"permuted", {512, 1}, UINT64_C(14541597737066234112)},
    {"", {0, 0}, 0},
    {"", {8, 1}, UINT64_C(14670234717521504292)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
