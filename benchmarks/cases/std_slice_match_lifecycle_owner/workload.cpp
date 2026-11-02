// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"allocation-control", {256, 0}, 35604103},
    {"contains-tail", {256, 1}, 35604110},
    {"prefix-last-miss", {256, 4}, 35604109},
    {"sorted-last-miss", {256, 7}, 35326183},
    {"", {0, 0}, 7},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
