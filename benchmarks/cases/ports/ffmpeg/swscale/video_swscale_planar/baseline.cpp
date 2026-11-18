// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>

using namespace video;
static int delta(int coefficient, byte chroma) {
    const auto table = (std::int64_t(coefficient) * 65536 + 32768) / 76309;
    return static_cast<int>((table * chroma >> 16) - (table >> 9));
}
static byte rgb(int value) {
    return std::clamp((value * 76309 + 76309 * 326 - 26214400 + 32768) >> 16, 0, 255);
}
static void forward(const byte *src, byte *dst) {
    for (unsigned y = 0; y < 12; ++y) for (unsigned x = 0; x < 16; ++x) {
        unsigned i = 16 * y + x, chroma = 8 * (y / 2) + x / 2;
        byte u = src[192 + chroma], v = src[240 + chroma], luma = src[i];
        dst[4 * i] = rgb(luma + delta(104597, v));
        dst[4 * i + 1] = rgb(luma + delta(-25675, u) + delta(-53279, v));
        dst[4 * i + 2] = rgb(luma + delta(132201, u));
        dst[4 * i + 3] = 255;
    }
}
static byte rounded_channel(int value) {
    return std::clamp((value + 1) >> 1, 0, 255);
}
static void direct(const byte *src, byte *__restrict dst) {
    for (unsigned row = 0; row < 2; ++row) {
        for (unsigned c = 0; c < 48; ++c) {
            int u = src[192 + c] - 128, v = src[240 + c] - 128;
            int r = (13075 * v) >> 12, b = (16525 * u) >> 12;
            int g = ((-3209 * u) >> 12) + ((-6660 * v) >> 12);
            for (unsigned dx = 0; dx < 2; ++dx) {
                unsigned i = row * 96 + 2 * c + dx;
                int y = (9539 * (src[i] - 16)) >> 12;
                dst[4 * i] = rounded_channel(y + r);
                dst[4 * i + 1] = rounded_channel(y + g);
                dst[4 * i + 2] = rounded_channel(y + b);
                dst[4 * i + 3] = 255;
            }
        }
    }
}
static void inverse(const byte *src, byte *dst) {
    for (unsigned y = 0; y < 12; y += 2) for (unsigned x = 0; x < 16; x += 2) {
        int r = 0, g = 0, b = 0;
        for (unsigned dy = 0; dy < 2; ++dy) for (unsigned dx = 0; dx < 2; ++dx) {
            unsigned i = 16 * (y + dy) + x + dx;
            auto *pixel = src + 3 * i;
            b += pixel[0]; g += pixel[1]; r += pixel[2];
            dst[i] = ((8414 * pixel[2] + 16519 * pixel[1] + 3208 * pixel[0]) >> 15) + 16;
        }
        r >>= 2; g >>= 2; b >>= 2;
        unsigned chroma = 8 * (y / 2) + x / 2;
        dst[192 + chroma] = ((-4865 * r - 9528 * g + 14392 * b) >> 15) + 128;
        dst[240 + chroma] = ((14392 * r - 12061 * g - 2332 * b) >> 15) + 128;
    }
}
extern "C" bool cpp_video_swscale_planar(const byte *src, size_t n, byte *dst, size_t cap, word mode, word *written) {
    const unsigned ins = mode == 1 ? 576 : 288, outs = mode == 1 ? 288 : 768;
    if (!admitted(read(src, n), write(dst, cap), result(written)) || n < ins || cap < outs) return false;
    switch (mode) {
    case 0: forward(src, dst); break;
    case 1: inverse(src, dst); break;
    case 2: direct(src, dst); break;
    default: return false;
    }
    *written = outs;
    return true;
}
