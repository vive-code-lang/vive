// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <algorithm>
#include <bit>
#include <cstring>

static uint32_t little(uint32_t x) {
    return std::endian::native == std::endian::little ? x : __builtin_bswap32(x);
}

extern "C" bool cpp_signed_row(const uint8_t *src, size_t n, uint8_t *dst, size_t m, uint64_t count) {
    if (!opt::valid(src,n) || !opt::valid(dst,m) || !opt::disjoint(src,n,dst,m)) return false;
    auto cells = std::min<uint64_t>(count, std::min(n,m)/4);
    for (size_t i = 0; i < cells; ++i) {
        uint32_t bits;
        std::memcpy(&bits,src+4*i,4);
        auto value = static_cast<float>(std::bit_cast<int32_t>(little(bits)));
        bits = little(std::bit_cast<uint32_t>(value));
        std::memcpy(dst+4*i,&bits,4);
    }
    return cells == count;
}
