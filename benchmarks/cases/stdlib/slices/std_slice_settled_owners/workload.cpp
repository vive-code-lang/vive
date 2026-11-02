// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<6> trials[]{
    {"tied-suffix", {192, 16, 1, 2, 0, 0}, UINT64_C(14368075271015167080)},
    {"reverse-prefix", {192, 144, 0, 4, 1, 0}, UINT64_C(1802081033458487912)},
    {"projection-refused", {192, 16, 1, 2, 0, 96}, UINT64_C(17468955656941676647)},
    {"settlement-refused", {192, 16, 1, 2, 0, 4192}, UINT64_C(17468955656941676647)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
