// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"mixed", {512, 0}, UINT64_C(7866949190695014559)},
    {"repeated", {512, 1}, UINT64_C(6642797957008790777)},
    {"ascending", {512, 2}, UINT64_C(16220177220465114880)},
    {"descending", {512, 3}, UINT64_C(16220177220465114880)},
    {"", {0, 0}, 0},
    {"", {17, 1}, UINT64_C(17534298107342620912)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
