// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"interior", {256, 32, 224, 17}, UINT64_C(15363010344889673003)},
    {"full", {256, 0, 256, 19}, UINT64_C(12749495108940743435)},
    {"", {0, 0, 0, 7}, 11},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
