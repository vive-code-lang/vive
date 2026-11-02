// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>

extern "C" bool cpp_video_bmp_rows(const video::byte *prefix, size_t prefix_size,
                                   const video::byte *suffix, size_t suffix_size,
                                   video::byte *target, size_t target_size,
                                   video::word origin, video::word pitch, video::word suffix_at,
                                   video::word row, video::word stride, video::word height, video::word big16) {
    using namespace video;
    if (!admitted(read(prefix, prefix_size), read(suffix, suffix_size), write(target, target_size)) ||
        big16 || !stride || row > stride || height > target_size / stride) return false;
    for (word y = 0; y < height; ++y) {
        const word at = origin + y * pitch;
        if (at < prefix_size) {
            if (row > prefix_size - at) return false;
        } else if (at < suffix_at || at - suffix_at > suffix_size || row > suffix_size - (at - suffix_at))
            return false;
    }
    for (word y = 0; y < height; ++y) {
        const word at = origin + (height - 1 - y) * pitch;
        const byte *src = at < prefix_size ? prefix + at : suffix + (at - suffix_at);
        std::memcpy(target + y * stride, src, row);
        std::memset(target + y * stride + row, 0, stride - row);
    }
    return true;
}
