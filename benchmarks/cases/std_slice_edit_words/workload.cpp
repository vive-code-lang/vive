// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<3> trials[]{
    {"forward", {272, 16, 0}, UINT64_C(5222059662883002767)},
    {"reverse", {272, 16, 1}, UINT64_C(6008660885141080463)},
    {"permuted", {272, 16, 2}, UINT64_C(11212084363428731279)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
