// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<5> trials[]{
    {"copy", {256, 16, 240, 1, 1}, UINT64_C(3807116932214714000)},
    {"repeat", {256, 64, 192, 4, 0}, UINT64_C(15846933393703407360)},
    {"", {2, 3, 4, 1, 1}, std::nullopt},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
