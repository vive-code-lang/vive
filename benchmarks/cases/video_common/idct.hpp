// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
namespace video {
inline std::array<int, 4> inverse(int x0, int x1, int x2, int x3) {
    int even = x0 + x2, odd = x0 - x2;
    int a = (x1 >> 1) - x3, b = x1 + (x3 >> 1);
    return {even + b, odd + a, odd - a, even - b};
}
template<bool dc>
bool idct(byte *pixels, std::size_t n, byte *coeff, std::size_t m, word stride, word *written) {
    if (!admitted(write(pixels, n), write(coeff, m), result(written))) return false;
    bool reverse = stride >> 63;
    const auto pitch = reverse ? -stride : stride;
    if (m < 32 || n < 4 || pitch > (n - 4) / 3) return false;
    auto pixel_row = [&](int y) { return pixels + (reverse ? 3 - y : y) * pitch; };
    auto load = [&](int i) { return static_cast<std::int16_t>(coeff[2*i] | (coeff[2*i+1] << 8)); };
    if constexpr (dc) {
        const int delta = (load(0) + 32) >> 6;
        for (int y = 0; y < 4; ++y) for (int x = 0; x < 4; ++x)
            pixel_row(y)[x] = std::clamp(pixel_row(y)[x] + delta, 0, 255);
        std::memset(coeff, 0, 2);
    } else {
        std::int16_t block[16];
        for (int i = 0; i < 16; ++i) block[i] = load(i);
        block[0] = static_cast<std::int16_t>(block[0] + 32);
        for (int x = 0; x < 4; ++x) {
            auto v = inverse(block[x], block[x + 4], block[x + 8], block[x + 12]);
            for (int j = 0; j < 4; ++j) block[4*j + x] = static_cast<std::int16_t>(v[j]);
        }
        for (int x = 0; x < 4; ++x) {
            auto v = inverse(block[4*x], block[4*x+1], block[4*x+2], block[4*x+3]);
            for (int y = 0; y < 4; ++y)
                pixel_row(y)[x] = std::clamp(pixel_row(y)[x] + (v[y] >> 6), 0, 255);
        }
        std::memset(coeff, 0, 32);
    }
    *written = 16;
    return true;
}
}
