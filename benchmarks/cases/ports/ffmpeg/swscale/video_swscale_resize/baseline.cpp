// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
#include <vector>

using namespace video;
static unsigned point(unsigned x, unsigned source, unsigned dest) {
    const unsigned step = ((source << 16) + dest / 2) / dest;
    return std::min(source - 1, (x * step + step / 2) >> 16);
}
template<size_t T>
static void filter_gray(const byte *input, byte *output, const std::array<int, T> &weights) {
    // The two-to-one phase is constant. At the edges FFmpeg folds the taps onto the first or last pixel.
    std::vector<std::array<unsigned, T>> plan(16);
    for (int x = 0; x < 16; ++x)
        for (unsigned j = 0; j < T; ++j)
            plan[x][j] = std::clamp(2 * x - int(T / 2) + 1 + int(j), 0, 31);
    std::vector<int> mid(16 * 4);
    for (unsigned y = 0; y < 4; ++y) {
        for (unsigned x = 0; x < 16; ++x) {
            int sum = 0;
            for (unsigned j = 0; j < T; ++j) sum += weights[j] * input[32 * y + plan[x][j]];
            mid[16 * y + x] = std::min(sum >> 7, 32767);
        }
    }
    std::transform(mid.begin(), mid.end(), output, [](int x) { return std::clamp((x + 64) >> 7, 0, 255); });
}
extern "C" bool cpp_video_swscale_resize(const byte *src, size_t n, byte *dst, size_t cap, word mode, word *written) {
    if (!admitted(read(src, n), write(dst, cap), result(written)) || mode >= 4) return false;
    const unsigned bpp = mode == 1 ? 4 : 1;
    const unsigned in = mode < 2 ? 32 * 11 * bpp : 32 * 4, out = mode < 2 ? 17 * 9 * bpp : 16 * 4;
    if (n < in || cap < out) return false;
    if (mode < 2) {
        for (unsigned y = 0; y < 9; ++y) for (unsigned x = 0; x < 17; ++x) {
            const auto *sample = src + (point(y, 11, 9) * 32 + point(x, 32, 17)) * bpp;
            auto *pixel = dst + (y * 17 + x) * bpp;
            std::memcpy(pixel, sample, bpp);
            if (bpp == 4 && pixel[3] >= 128 && pixel[3] < 255) ++pixel[3];
        }
    } else if (mode == 2) {
        filter_gray(src, dst, std::array<int, 4>{2048, 6144, 6144, 2048});
    } else {
        filter_gray(src, dst, std::array<int, 8>{-230, -692, 1972, 7142, 7142, 1972, -692, -230});
    }
    *written = out;
    return true;
}
