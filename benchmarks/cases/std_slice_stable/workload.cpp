// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"mixed", {512, 0}, UINT64_C(3338900117457082609)},
    {"sorted", {512, 1}, UINT64_C(5469466673551838465)},
    {"reverse", {512, 2}, UINT64_C(7799460805944347905)},
    {"equal", {512, 3}, UINT64_C(8501683784324701697)},
    {"", {0, 0}, 1},
    {"", {8, 1}, UINT64_C(3747160138369112185)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
