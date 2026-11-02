// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<8> trials[]{
    {"fresh", {128, 0, 128, 0, 0, 128, 0, 0}, UINT64_C(12887554106686961728)},
    {"extend", {128, 32, 128, 1, 16, 128, 0, 0}, UINT64_C(9824373091068145592)},
    {"partial", {128, 16, 112, 1, 16, 3, 0, 0}, UINT64_C(18350159173439665534)},
    {"", {2, 3, 4, 0, 0, 1, 0, 0}, std::nullopt},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
