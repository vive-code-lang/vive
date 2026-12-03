// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"

using Row = std::uint64_t[49];

extern "C" bool cpp_typed_histogram(Row *rows, size_t count, const uint8_t *samples, size_t n) {
    if ((count && reinterpret_cast<std::uintptr_t>(rows) % alignof(Row)) ||
        count > SIZE_MAX / sizeof(Row) || !opt::valid(rows, count * sizeof(Row)) ||
        !opt::valid(samples, n) || !opt::disjoint(rows, count * sizeof(Row), samples, n))
        return false;
    for (size_t i = 0; i < n; ++i) {
        const unsigned channel = samples[i] >> 6, bin = samples[i] & 63;
        if (channel >= count || bin >= 48) return false;
        ++rows[channel][1 + bin];
        ++rows[channel][0];
    }
    return true;
}
