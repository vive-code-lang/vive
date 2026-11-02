// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>

extern "C" bool cpp_video_vc3_weights(const video::byte *input, std::size_t size,
                                      video::byte *output, std::size_t capacity,
                                      video::word scale, video::word big) {
    if (size < 64 || capacity < 256 || scale > 2047 ||
        !video::admitted(video::Span(input,size,false), video::Span(output,capacity,true))) return false;
    for (unsigned i = 0; i < 64; ++i) {
        auto value = std::uint32_t(input[i]) * std::uint32_t(scale);
        if (bool(big) != (__BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)) value = __builtin_bswap32(value);
        std::memcpy(output + 4*i, &value, sizeof(value));
    }
    return true;
}
