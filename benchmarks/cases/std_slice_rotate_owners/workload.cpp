// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"one-left", {272, 16, 1, 0}, UINT64_C(12419198788412147983)},
    {"half-right", {272, 16, 128, 1}, UINT64_C(14922609357725923599)},
    {"uneven-left", {273, 16, 37, 0}, UINT64_C(15930826236293402688)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
