// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "row.hpp"
using masked::byte;
using masked::word;

template<unsigned width, bool big>
static bool threshold(const byte *src, const byte *ref, byte *dst, std::size_t size,
                      std::size_t available, word mode, word cutoff) {
    return masked::map<width, big>(dst, size, available, [&](std::size_t i) {
        word value = masked::load<width, big>(src + i);
        word reference = masked::load<width, big>(ref + i);
        if (mode) return std::min(value, reference > cutoff ? reference - cutoff : 0);
        word difference = std::max(value, reference) - std::min(value, reference);
        return difference > cutoff ? reference : value;
    });
}

extern "C" bool cpp_video_masked_threshold(const byte *src, std::size_t a, const byte *ref,
        std::size_t b, byte *dst, std::size_t size, word step, word big, word mode, word cutoff) {
    if (!video::admitted(video::read(src, a), video::read(ref, b), video::write(dst, size)))
        return false;
    auto available = std::min(a, b);
    if (step == 1) return threshold<1, false>(src, ref, dst, size, available, mode, cutoff);
    if (big) return threshold<2, true>(src, ref, dst, size, available, mode, cutoff);
    return threshold<2, false>(src, ref, dst, size, available, mode, cutoff);
}
