// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>

extern "C" bool cpp_video_bmp_palette(const video::byte *source, size_t source_size,
                                      video::byte *target, size_t target_size,
                                      video::word format, video::word big_endian) {
    using namespace video;
    if (!admitted(read(source, source_size), write(target, target_size)) ||
        format != 10 || source_size < 1024 || target_size < 1078) return false;
    for (size_t index = 0; index < 256; ++index) {
        std::uint32_t color;
        std::memcpy(&color, source + 4 * index, sizeof color);
        constexpr bool native_big = __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__;
        if (bool(big_endian) != native_big) color = __builtin_bswap32(color);
        color &= 0x00ffffffu;
        if (native_big) color = __builtin_bswap32(color);
        std::memcpy(target + 54 + 4 * index, &color, sizeof color);
    }
    return true;
}
