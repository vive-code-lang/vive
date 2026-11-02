// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "ranges.hpp"
#include <algorithm>
#include <cstring>

namespace masked {
using video::byte;
using video::word;

template<unsigned width, bool big>
inline unsigned load(const byte *p) {
    if constexpr (width == 1) return *p;
    std::uint16_t value;
    std::memcpy(&value, p, sizeof(value));
    if constexpr (big != (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__))
        value = __builtin_bswap16(value);
    return value;
}

template<unsigned width, bool big, class Pixel>
inline bool map(byte *__restrict dst, std::size_t bytes, std::size_t available, Pixel pixel) {
    auto end = std::min(bytes, available) / width * width;
    for (std::size_t offset = 0; offset < end; offset += width) {
        if constexpr (width == 1) {
            dst[offset] = static_cast<byte>(pixel(offset));
        } else {
            auto value = static_cast<std::uint16_t>(pixel(offset));
            if constexpr (big != (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__))
                value = __builtin_bswap16(value);
            std::memcpy(dst + offset, &value, sizeof(value));
        }
    }
    return end == bytes;
}
}
