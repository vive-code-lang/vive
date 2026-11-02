// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "row.hpp"
using masked::byte;
using masked::word;

template<unsigned width, bool big>
static bool clamp(const byte *base, const byte *dark, const byte *bright, byte *dst,
                  std::size_t size, std::size_t available, word limits) {
    const word under = limits >> 16, over = limits & 65535;
    return masked::map<width, big>(dst, size, available, [&](std::size_t i) {
        word low = masked::load<width, big>(dark + i);
        low = low > under ? low - under : 0;
        word high = masked::load<width, big>(bright + i) + over;
        return std::min(high, std::max(low, word(masked::load<width, big>(base + i))));
    });
}

extern "C" bool cpp_video_masked_clamp(const byte *base, std::size_t a, const byte *dark,
        std::size_t b, const byte *bright, std::size_t c, byte *dst, std::size_t size,
        word step, word big, word limits) {
    if (!video::admitted(video::read(base, a), video::read(dark, b), video::read(bright, c),
                         video::write(dst, size))) return false;
    auto available = std::min({a, b, c});
    if (step == 1) return clamp<1, false>(base, dark, bright, dst, size, available, limits);
    if (big) return clamp<2, true>(base, dark, bright, dst, size, available, limits);
    return clamp<2, false>(base, dark, bright, dst, size, available, limits);
}
