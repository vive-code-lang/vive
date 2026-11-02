// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<5> trials[]{
    {"forward", {257, 7, 0, 0, 257}, UINT64_C(4347205294059940611)},
    {"reverse", {257, 7, 1, 0, 257}, UINT64_C(4347205294059940611)},
    {"inclusive", {257, 7, 2, 1, 257}, UINT64_C(10403609725236378371)},
    {"bounded", {257, 7, 3, 0, 4}, UINT64_C(7853721133024595997)},
    {"reverse-bounded", {257, 7, 4, 0, 4}, UINT64_C(18165865501473097367)},
    {"adjacent-alternating", {257, 7, 5, 1, 257}, UINT64_C(9347124100922693314)},
    {"adjacent-immediate", {257, 7, 6, 1, 257}, UINT64_C(12746187989689097266)},
    {"adjacent-reverse", {257, 7, 7, 1, 257}, UINT64_C(12746187989689097266)},
    {"detach-front", {257, 8, 8, 0, 32}, UINT64_C(12760989443084973473)},
    {"detach-back", {257, 8, 10, 0, 32}, UINT64_C(6695981597317723553)},
    {"detach-ends", {257, 8, 13, 0, 128}, UINT64_C(1555669154733216385)},
    {"whole-singletons-4096", {4096, 0, 6, 0, UINT64_MAX}, UINT64_C(10603579222605309919)},
    {"whole-singletons-65536", {65536, 0, 6, 0, UINT64_MAX}, UINT64_C(2827196081591451615)},
    {"middle-singletons-65536", {65536, 0, 6, 1, UINT64_MAX}, UINT64_C(13894405000321400799)},
    {"whole-singletons-back-65536", {65536, 0, 7, 0, UINT64_MAX}, UINT64_C(2827196081591451615)},
    {"middle-singletons-back-65536", {65536, 0, 7, 1, UINT64_MAX}, UINT64_C(13894405000321400799)},
    {"middle-eights-back-65536", {65536, 7, 7, 1, UINT64_MAX}, UINT64_C(5509896986912427999)},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
