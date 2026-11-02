// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"mixed", {512, 0}, UINT64_C(2269552146026511955)},
    {"repeated", {512, 1}, UINT64_C(2251523133)},
    {"ascending", {512, 2}, UINT64_C(38711971840)},
    {"descending", {512, 3}, UINT64_C(38711971840)},
    {"", {0, 0}, 0},
    {"", {17, 1}, 50333126},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
