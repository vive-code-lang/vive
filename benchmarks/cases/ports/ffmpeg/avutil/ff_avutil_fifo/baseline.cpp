// SPDX-License-Identifier: LGPL-2.1-or-later
#include <algorithm>
#include <cstdint>
#include <cstring>
using Word = std::uint64_t;
extern "C" bool transfer(const std::uint8_t *src, Word src_size, std::uint8_t *dst, Word dst_size,
                         Word width, Word capacity, Word at, Word used, Word count, Word writing, Word *end) {
    if (count > (writing ? capacity - used : used)) return false;
    Word external = 0;
    while (count) {
        if (at >= capacity) return false;
        Word part = std::min(count, capacity - at), bytes = part * width;
        Word from = writing ? external : at * width, to = writing ? at * width : external;
        if (from > src_size || bytes > src_size - from || to > dst_size || bytes > dst_size - to) return false;
        std::memcpy(dst + to, src + from, bytes);
        at += part;
        if (at == capacity) at = 0;
        count -= part;
        external += bytes;
    }
    *end = at;
    return true;
}
