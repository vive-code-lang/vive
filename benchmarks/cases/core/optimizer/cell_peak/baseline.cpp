// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <algorithm>
#include <bit>
#include <cstring>

extern "C" bool cpp_cell_peak(const uint8_t *p, size_t n, uint64_t seed,
                              uint64_t divisor, uint64_t *out) {
    if (!opt::admitted(p, n, out) || !divisor) return false;
    uint32_t peak = 0;
    for (size_t i = 0; i < n/4; ++i) {
        uint32_t x;
        std::memcpy(&x, p + 4*i, 4);
        if constexpr (std::endian::native == std::endian::big) x = __builtin_bswap32(x);
        peak = std::max(peak, x);
    }
    *out = (seed / divisor) ^ peak;
    return true;
}
