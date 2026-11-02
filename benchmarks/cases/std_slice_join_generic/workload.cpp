// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<3> trials[]{
    {"many-short", {64, 4, 1}, UINT64_C(14009368896775195006)},
    {"few-wide", {4, 64, 4}, UINT64_C(5564518874714153480)},
    {"", {0, 8, 1}, 0},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
