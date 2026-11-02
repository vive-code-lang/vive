// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"mixed", {512, 0}, UINT64_C(16706443309001018532)},
    {"repeated", {512, 1}, UINT64_C(605210723136)},
    {"ascending", {512, 2}, UINT64_C(9991221679002)},
    {"descending", {512, 3}, UINT64_C(9991221679002)},
    {"", {0, 0}, 0},
    {"", {17, 1}, UINT64_C(13769750018)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
