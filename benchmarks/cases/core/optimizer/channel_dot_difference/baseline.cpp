// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <algorithm>
#include <bit>
#include <cstring>

static uint64_t little(uint64_t x) {
    return std::endian::native == std::endian::little ? x : __builtin_bswap64(x);
}

extern "C" bool cpp_channel_dot_difference(const uint8_t *src, size_t ns,
                                            uint8_t *dst, size_t nd, uint64_t n) {
#pragma clang fp contract(off)
    if (!opt::valid(src,ns) || !opt::valid(dst,nd) || !opt::disjoint(src,ns,dst,nd)) return false;
    auto count = std::min<uint64_t>(n, std::min(ns/64, nd/8));
    for (size_t i = 0; i < count; ++i) {
        auto x = [&](int field) {
            uint64_t bits;
            std::memcpy(&bits, src+64*i+8*field, 8);
            return std::bit_cast<double>(little(bits));
        };
        auto y = (x(0)*x(1) + x(2)*x(3)) - (x(4)*x(5) + x(6)*x(7));
        auto bits = little(std::bit_cast<uint64_t>(y));
        std::memcpy(dst+8*i, &bits, 8);
    }
    return count == n;
}
