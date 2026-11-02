// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<6> trials[]{
    {"gapped", {257, 16, 80, 96, 160, 0}, UINT64_C(8678478584668464589)},
    {"nested-reversed", {257, 96, 160, 16, 80, 1}, UINT64_C(2089198117239301581)},
    {"overlap-refused", {257, 16, 80, 32, 96, 0}, UINT64_C(16489039023899127179)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
