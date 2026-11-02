#include "views.hpp"
#include <bit>
#include <cstring>
using Byte = std::uint8_t; using Word = std::uint64_t;

extern "C" bool cpp_field(const Byte *src, std::size_t n, Word pos, Word limit, Word width, Word mode,
                          Word *value, Word *next) {
    if (!format::admit(format::read(src,n),format::out(value),format::out(next)) || n > UINT64_MAX/8 ||
        pos > n*8) return false;
    if (mode == 3) {
        Word cursor = pos;
        while (cursor < n*8 && ((src[cursor/8] >> (cursor%8)) & 1)) ++cursor;
        if (cursor == n*8 || cursor-pos > width) return false;
        *value = cursor-pos; *next = cursor+1;
        return true;
    }
    if (width > 64 || width > n*8-pos || (mode == 0 && (pos > limit || width > limit-pos))) return false;
    const bool le = mode == 2;
    Word result = 0;
    if (width && n-pos/8 >= 8 && width <= 64-pos%8) {
        Word word;
        std::memcpy(&word,src+pos/8,8);
        if (le != (std::endian::native == std::endian::little)) word = __builtin_bswap64(word);
        auto shift = le ? pos%8 : 64-width-pos%8;
        result = (word>>shift) & (width == 64 ? UINT64_MAX : (Word{1}<<width)-1);
    } else {
        for (Word used = 0; used < width;) {
            Word at = pos+used, offset = at%8, take = std::min(8-offset,width-used);
            Word part = (src[at/8] >> (le ? offset : 8-offset-take)) & ((Word{1}<<take)-1);
            result = le ? result | (part<<used) : (result<<take) | part;
            used += take;
        }
    }
    if (mode == 1 && width && width < 64 && (result & (Word{1}<<(width-1)))) result |= UINT64_MAX<<width;
    *value = result; *next = pos+width;
    return true;
}
