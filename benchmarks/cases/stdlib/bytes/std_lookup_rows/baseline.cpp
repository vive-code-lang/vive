// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"
#include <algorithm>
#include <cstring>

template<size_t W>
static bool copy_rows(const uint8_t *src, const uint8_t *table, size_t bytes,
                      size_t rows, size_t count, size_t pitch, uint8_t *dst, size_t space) {
    const size_t entries = bytes / W;
    for (size_t r = 0; r < rows; ++r) {
        if (count > space / W) return false;
        const auto *keys = src + r*pitch;
        size_t end = count;
        if (entries < 256)
            end = std::find_if(keys, keys+count, [&](uint8_t k) { return k >= entries; }) - keys;
        for (size_t i = 0; i < end; ++i)
            std::memcpy(dst + i*W, table + keys[i]*W, W);
        if (end < count) return false;
        dst += count*W;
        space -= count*W;
    }
    return true;
}

extern "C" bool cpp_std_lookup_rows(const uint8_t *src, size_t n, const uint8_t *table, size_t bytes,
        uint64_t width, uint64_t rows, uint64_t count, uint64_t pitch, uint8_t *dst, size_t space) {
    if (!opt::valid(src,n) || !opt::valid(table,bytes) || !opt::valid(dst,space) ||
        !opt::disjoint(src,n,dst,space) || !opt::disjoint(table,bytes,dst,space)) return false;
    if (!rows || !count) return true;
    if (count > n || (rows > 1 && (pitch >> 63 || pitch > (n-count)/(rows-1)))) return false;
    auto copy = width == 1 ? copy_rows<1> : width == 2 ? copy_rows<2> :
                width == 4 ? copy_rows<4> : width == 8 ? copy_rows<8> : nullptr;
    return copy && copy(src,table,bytes,rows,count,pitch,dst,space);
}
