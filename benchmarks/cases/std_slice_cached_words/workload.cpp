// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"scattered", {512, 16, 0, 3}, UINT64_C(14386567916910654791)},
    {"repeated", {512, 16, 1, 2}, UINT64_C(8686844574393230823)},
    {"already-ordered", {512, 16, 0, 0}, UINT64_C(14289556670623284999)},
    {"equal", {512, 16, 0, 5}, UINT64_C(5744894469896961799)},
    {"reverse-order", {512, 16, 0, 1}, UINT64_C(6974524034386258439)},
    {"two-runs", {512, 16, 0, 4}, UINT64_C(2827588033020125447)},
    {"", {0, 0, 0, 0}, 7},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
