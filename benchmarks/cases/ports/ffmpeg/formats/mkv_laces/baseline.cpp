#include "views.hpp"

using namespace format;

namespace {
bool frame_size(const Byte *src, std::size_t n, std::size_t &pos, Word mode,
                unsigned index, std::int64_t &size) {
    if (mode == 1) {
        size = 0;
        for (;;) {
            if (pos == n) return false;
            const auto octet = src[pos++];
            size += octet;
            if (octet < 255) return true;
        }
    }
    if (pos == n || !src[pos]) return false;
    unsigned width = 1, marker = 128;
    while (src[pos] < marker) { marker >>= 1; ++width; }
    if (width > n - pos) return false;
    std::int64_t value = src[pos++] & (marker - 1);
    for (unsigned i = 1; i < width; ++i) value = (value << 8) | src[pos++];
    const auto bias = (INT64_C(1) << (7 * width - 1)) - 1;
    size = index ? size + value - bias : value;
    return size >= 0;
}

void store_size(Byte *dst, std::uint32_t value) {
    for (unsigned i = 0; i < 4; ++i) dst[i] = static_cast<Byte>(value >> (8 * i));
}
}

extern "C" bool cpp_mkv_laces(const Byte *src, std::size_t n, Word mode, Byte *table,
                              std::size_t capacity, Word *offset, Word *frames) {
    if (!admit(read(src,n), write(table,capacity), out(offset), out(frames)) ||
        n > INT32_MAX || mode > 3) return false;
    if (mode && (n == 0 || src[0] == 0)) return false;
    const unsigned count = mode ? unsigned(src[0]) + 1 : 1;
    if (capacity < 4 * count) return false;

    std::size_t pos = mode ? 1 : 0;
    if (mode == 0 || mode == 2) {
        const auto span = n - pos;
        if (span % count) return false;
        const auto size = static_cast<std::uint32_t>(span / count);
        for (unsigned i = 0; i < count; ++i) store_size(table + 4*i, size);
    } else {
        std::array<std::uint32_t,256> sizes;
        std::size_t total = 0;
        std::int64_t size = 0;
        for (unsigned i = 0; i + 1 < count; ++i) {
            if (!frame_size(src,n,pos,mode,i,size) || total + Word(size) > n - pos)
                return false;
            sizes[i] = static_cast<std::uint32_t>(size);
            total += sizes[i];
        }
        sizes[count-1] = static_cast<std::uint32_t>(n - pos - total);
        for (unsigned i = 0; i < count; ++i) store_size(table + 4*i, sizes[i]);
    }
    *offset = pos;
    *frames = count;
    return true;
}
