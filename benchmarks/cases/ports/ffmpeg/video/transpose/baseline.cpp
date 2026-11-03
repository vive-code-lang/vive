// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>

extern "C" bool cpp_transpose(const std::uint8_t *src, std::size_t n,
                              std::uint8_t *dst, std::size_t cap) {
    if (!video::admitted(video::read(src, n), video::write(dst, cap))) return false;
    constexpr unsigned width = 192, height = 128, pitch = (width + 16) * 4;
    auto pixel = [&](unsigned x, unsigned y) {
        std::memcpy(dst + 4 * (x * height + y), src + y * pitch + 4 * x, 4);
    };
    if (n >= (height - 1) * pitch + 4 * width && cap >= width * height * 4) {
        for (unsigned x0 = 0; x0 < width; x0 += 8)
            for (unsigned y0 = 0; y0 < height; y0 += 8)
                for (unsigned x = x0; x < x0 + 8; ++x)
                    for (unsigned y = y0; y < y0 + 8; ++y) pixel(x, y);
    } else {
        for (unsigned x = 0; x < width; ++x)
            for (unsigned y = 0; y < height; ++y) {
                if (y * pitch + 4 * x + 4 > n || 4 * (x * height + y + 1) > cap)
                    return false;
                pixel(x, y);
            }
    }
    return true;
}
