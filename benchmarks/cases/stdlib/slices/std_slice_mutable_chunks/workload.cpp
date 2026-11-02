// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<4> trials[]{
    {"chunks", {257, 8, 0, 0}, UINT64_C(1609887612422668748)},
    {"reverse-alternating", {257, 8, 1, 1}, UINT64_C(8178336531005522380)},
    {"exact-remainder", {257, 8, 2, 0}, UINT64_C(1609887612422668748)},
    {"reverse-exact", {257, 8, 3, 1}, UINT64_C(8178336531005522380)},
    {"first-child", {257, 8, 4, 0}, UINT64_C(869269364842228012)},
    {"split-last", {257, 8, 7, 0}, UINT64_C(2476603516044545101)},
    {"shared-middle", {257, 8, 8, 0}, UINT64_C(12643895482069324634)},
    {"shared-reverse-middle", {257, 127, 9, 0}, UINT64_C(1143329929259317931)},
    {"mutable-middle", {257, 8, 10, 0}, UINT64_C(12565086340389472589)},
    {"mutable-reverse-middle", {257, 127, 11, 0}, UINT64_C(4164413643766321997)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
