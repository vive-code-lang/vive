#include "text.hpp"
#include <array>

static unsigned scalar_width(Byte lead) {
    return lead < 128 ? 1 : lead < 224 ? 2 : lead < 240 ? 3 : 4;
}
static unsigned encode_scalar(Word scalar, std::array<char,4>& bytes) {
    unsigned width = scalar <= 127 ? 1 : scalar <= 2047 ? 2 : scalar <= 65535 ? 3 : 4;
    for (unsigned i = width-1; i > 0; --i) {
        bytes[i] = char(128 | (scalar & 63));
        scalar >>= 6;
    }
    constexpr Byte prefix[]{0,0,192,224,240};
    bytes[0] = char(prefix[width] | scalar);
    return width;
}

extern "C" bool vive_text_utf8_indexed(const Byte *raw, std::size_t n, Byte *out, std::size_t,
                                       Word spare, Word fill, Word op, Word scalar, Word lo, Word hi, Word *tag) {
    if (op >= UINT64_MAX - 1) return vive_text_elapsed(op, tag);
    std::string dest;
    dest.reserve(n + spare);
    dest.assign(reinterpret_cast<const char *>(raw), n);
    dest.resize(fill);
    Word result = 0;
    text_mark(1);
    if (!text_boundary(dest, lo)) return false;
    if (op == 5) {
        if (scalar > 0x10ffff || (scalar >= 0xd800 && scalar <= 0xdfff)) return false;
        std::array<char,4> bytes;
        unsigned width = encode_scalar(scalar, bytes);
        dest.insert(lo, bytes.data(), width);
        result = scalar;
    } else if (op == 6) {
        Byte lead = dest[lo];
        unsigned width = scalar_width(lead);
        result = width == 1 ? lead : lead & (127U >> width);
        for (unsigned i = 1; i < width; ++i) result = (result << 6) | (Byte(dest[lo+i]) & 63);
        dest.erase(lo,width);
    } else {
        if (lo > hi || !text_boundary(dest, hi)) return false;
        dest.erase(lo,hi-lo);
    }
    text_mark(2);
    const Word fields[]{0,dest.size(),dest.capacity(),result};
    for (unsigned i = 0; i < 4; ++i) frame_word(out,i,fields[i]);
    std::memcpy(out+32, dest.data(), dest.size());
    *tag = 0;
    return true;
}
