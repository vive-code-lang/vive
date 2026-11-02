// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"nearly-ordered", {512, 16, 1, 4}, UINT64_C(4176211406072782567)},
    {"mixed", {512, 16, 1, 3}, UINT64_C(17227654335308478302)},
    {"repeated-prefix", {512, 384, 0, 2}, UINT64_C(14147395523796516517)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
