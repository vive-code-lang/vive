// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "scalar.hpp"

namespace {
constexpr slice_bench::Trial<2> trials[]{
    {"full-prefix", {256, 0}, UINT64_C(15603556153776091207)},
    {"early-unsorted", {256, 1}, UINT64_C(5661045749354117127)},
    {"minmax", {256, 2}, UINT64_C(4260389694401828291)},
    {"separate-extrema", {256, 3}, UINT64_C(4260389694401828291)},
    {"short-minmax", {16, 2}, UINT64_C(17451332185410420175)},
    {"", {0, 2}, UINT64_C(17277545350390444039)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::replay(symbol, settings, trials);
}
