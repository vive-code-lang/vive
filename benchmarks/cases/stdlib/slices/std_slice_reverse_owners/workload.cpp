// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "resident.hpp"

namespace {
constexpr slice_bench::Trial<3> trials[]{
    {"prefix", {256, 192, 0}, UINT64_C(4123092545434977415)},
    {"siblings", {256, 97, 1}, UINT64_C(15031415654779691143)},
    {"", {8, 9, 1}, std::nullopt},
};
}

bench::Sample bench::exercise(void *symbol, const Settings& settings) {
    return slice_bench::resident(symbol, settings, trials);
}
