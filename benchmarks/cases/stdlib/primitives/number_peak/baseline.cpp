// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <algorithm>
#include <bit>
#include <cstring>

extern "C" bool cpp_number_peak(const uint8_t *p, size_t n, uint64_t low, uint64_t *out) {
    if (!opt::admitted(p, n, out)) return false;
    constexpr uint32_t sign = 0x80000000u;
    uint32_t best = 0, reverse = low ? UINT32_MAX : 0;
    for (size_t i = 0; i < n/4; ++i) {
        uint32_t x;
        std::memcpy(&x, p + 4*i, 4);
        if constexpr (std::endian::native == std::endian::big) x = __builtin_bswap32(x);
        uint32_t key = x & sign ? ~x : x ^ sign;
        uint32_t valid = -uint32_t((x & ~sign) <= 0x7f800000u);
        best = std::max(best, (key ^ reverse) & valid);
    }
    uint32_t key = best ^ reverse;
    *out = !best ? 0x7fc00000u : key & sign ? key ^ sign : ~key;
    return true;
}
