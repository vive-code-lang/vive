// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>

using namespace video;
static byte gray(const byte *rgb) {
    const auto luma = (8414u * rgb[0] + 16519u * rgb[1] + 3208u * rgb[2] + 524544u) >> 9;
    const auto value = luma * 38156u;
    return value < 39084288u ? 0 : std::min(255u, (((value - 39084288u) >> 14) + 64u) >> 7);
}
extern "C" bool cpp_video_swscale_packed(const byte *src, size_t n, byte *dst, size_t cap, word mode, word *written) {
    constexpr unsigned src_size[]{1, 3, 4, 4}, dst_size[]{4, 4, 3, 1};
    constexpr unsigned pixels = 31 * 4;
    if (!admitted(read(src, n), write(dst, cap), result(written)) || mode >= 4
        || n < pixels * src_size[mode] || cap < pixels * dst_size[mode]) return false;
    for (unsigned i = 0; i < pixels; ++i, src += src_size[mode], dst += dst_size[mode]) {
        switch (mode) {
        case 0: std::fill_n(dst, 3, *src); dst[3] = 255; break;
        case 1: std::memcpy(dst, src, 3); dst[3] = 255; break;
        case 2: std::memcpy(dst, src, 3); break;
        case 3: *dst = gray(src); break;
        }
    }
    *written = pixels * dst_size[mode];
    return true;
}
