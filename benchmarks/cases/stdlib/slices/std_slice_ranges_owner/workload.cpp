// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<8> trials[]{
    {"separate", {128, 128, 16, 80, 32, 96, 0, 0}, UINT64_C(16250520930540325199)},
    {"siblings", {128, 0, 0, 48, 80, 128, 1, 0}, UINT64_C(17680901443995537807)},
    {"", {8, 0, 0, 5, 3, 8, 1, 0}, UINT64_C(10731160085349834)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
