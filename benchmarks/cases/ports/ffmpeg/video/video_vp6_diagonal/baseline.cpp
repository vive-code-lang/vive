// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <array>

using video::byte;
using video::word;
using Taps = std::array<int, 4>;

static byte sample(byte a, byte b, byte c, byte d, const Taps &weights) {
    int value = a*weights[0] + b*weights[1] + c*weights[2] + d*weights[3] + 64;
    return byte(std::clamp(value >> 7, 0, 255));
}

static bool fits(word offset, std::size_t count, std::size_t capacity) {
    return offset <= capacity && count <= capacity - std::size_t(offset);
}

static bool filter(const byte *__restrict source, std::size_t source_size,
                   byte *__restrict dest, std::size_t dest_size,
                   byte *__restrict scratch, std::size_t scratch_size,
                   word first, word output, word stride, const Taps &h, const Taps &v) {
    for (unsigned y = 0; y < 11; ++y, first += stride) {
        if (!fits(first, 11, source_size) || !fits(8*y, 8, scratch_size)) return false;
        const byte *row = source + first;
        for (unsigned x = 0; x < 8; ++x)
            scratch[8*y+x] = sample(row[x], row[x+1], row[x+2], row[x+3], h);
    }
    for (unsigned y = 0; y < 8; ++y, output += stride) {
        if (!fits(output, 8, dest_size)) return false;
        const byte *row = scratch + 8*y;
        for (unsigned x = 0; x < 8; ++x)
            dest[output+x] = sample(row[x], row[x+8], row[x+16], row[x+24], v);
    }
    return true;
}

extern "C" bool cpp_video_vp6_diagonal(const byte *source, std::size_t source_size,
                                       byte *dest, std::size_t dest_size,
                                       byte *scratch, std::size_t scratch_size,
                                       word first, word output, word stride,
                                       word h0, word h1, word h2, word h3,
                                       word v0, word v1, word v2, word v3) {
    if (!video::admitted(video::read(source, source_size), video::write(dest, dest_size),
                         video::write(scratch, scratch_size))) return false;
    const Taps h{int(std::int16_t(h0)), int(std::int16_t(h1)), int(std::int16_t(h2)), int(std::int16_t(h3))};
    const Taps v{int(std::int16_t(v0)), int(std::int16_t(v1)), int(std::int16_t(v2)), int(std::int16_t(v3))};
    return filter(source, source_size, dest, dest_size, scratch, scratch_size, first, output, stride, h, v);
}
