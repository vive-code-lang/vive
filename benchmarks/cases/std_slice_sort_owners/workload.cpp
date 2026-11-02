// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"mixed", {512, 0}, UINT64_C(10296258176363280578)},
    {"repeated", {512, 1}, UINT64_C(7922595771146836398)},
    {"ascending", {512, 2}, UINT64_C(10919890678485876224)},
    {"descending", {512, 3}, UINT64_C(10919890678485876224)},
    {"", {0, 0}, 0},
    {"", {17, 1}, UINT64_C(6831501777624822154)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
