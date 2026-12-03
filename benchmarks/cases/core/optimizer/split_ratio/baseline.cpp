// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <algorithm>
#include <bit>
#include <cstring>

static uint64_t little(uint64_t bits) {
    return std::endian::native == std::endian::little ? bits : __builtin_bswap64(bits);
}

extern "C" bool cpp_split_ratio(const uint8_t *a, size_t na, const uint8_t *b, size_t nb,
                                uint8_t *dst, size_t n, uint64_t count, uint64_t base) {
    if (!opt::valid(a,na) || !opt::valid(b,nb) || !opt::valid(dst,n) ||
        !opt::disjoint(a,na,dst,n) || !opt::disjoint(b,nb,dst,n)) return false;
    auto divide = [&](size_t i) {
        uint64_t x, y;
        std::memcpy(&x,a+8*i,8);
        std::memcpy(&y,b+8*i,8);
        auto q = std::bit_cast<double>(little(x)) / std::bit_cast<double>(little(y));
        auto bits = little(std::bit_cast<uint64_t>(q));
        std::memcpy(dst+8*i,&bits,8);
        return uint32_t(little(x) >> 32);
    };
    auto rows = std::min<uint64_t>(count, std::min({na,nb,n}) / 8);
    auto both = std::min(rows, base <= n ? (n-base)/4 : 0);
    for (size_t i = 0; i < both; ++i) {
        auto high = divide(i);
        if constexpr (std::endian::native == std::endian::little) high = __builtin_bswap32(high);
        std::memcpy(dst+base+4*i,&high,4);
    }
    if (both < rows) divide(both);
    return both == count;
}
