// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"minimum", {512, 16, 3, 0}, UINT64_C(3863908260291635637)},
    {"maximum", {512, 16, 3, 495}, UINT64_C(8727865767672382505)},
    {"mixed-middle", {512, 16, 3, 248}, UINT64_C(4830678488060156065)},
    {"mountain-middle", {512, 16, 4, 248}, UINT64_C(3359151353841085931)},
    {"repeated-middle", {512, 16, 2, 248}, UINT64_C(4175575708454433341)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
