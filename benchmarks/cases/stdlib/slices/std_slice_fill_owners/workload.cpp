// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<5> trials[]{
    {"generate", {128, 16, 112, 0, UINT64_C(18446744073709551615)}, UINT64_C(8569923188042200011)},
    {"reuse", {128, 16, 112, 1, UINT64_C(18446744073709551615)}, UINT64_C(14464178791712676122)},
    {"", {1, 2, 2, 1, UINT64_C(18446744073709551615)}, 14157},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
