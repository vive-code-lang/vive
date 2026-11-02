#include "views.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
using Byte = std::uint8_t;
using Word = std::uint64_t;

extern "C" bool cpp_base64_encode(const Byte *src, std::size_t n, Byte *dst, std::size_t cap,
                                  const Byte *alphabet, std::size_t width, Word *used) {
    if (!format::admit(format::read(src,n),format::write(dst,cap),format::read(alphabet,width),
                       format::out(used)) || width < 64 || n > SIZE_MAX-2 || (n+2)/3 > cap/4) return false;
    std::size_t i = 0, out = 0;
    for (; n-i >= 3; i += 3) {
        unsigned x = (src[i]<<16) | (src[i+1]<<8) | src[i+2];
        dst[out++] = alphabet[x>>18]; dst[out++] = alphabet[(x>>12)&63];
        dst[out++] = alphabet[(x>>6)&63]; dst[out++] = alphabet[x&63];
    }
    if (i < n) {
        unsigned x = (src[i]<<16) | (i+1 < n ? src[i+1]<<8 : 0);
        dst[out++] = alphabet[x>>18]; dst[out++] = alphabet[(x>>12)&63];
        dst[out++] = i+1 < n ? alphabet[(x>>6)&63] : '=';
        dst[out++] = '=';
    }
    *used = out;
    return true;
}

extern "C" bool cpp_base64_decode(const Byte *src, std::size_t n, Byte *dst, std::size_t cap,
                                  const Byte *table, std::size_t width, Word *consumed, Word *written) {
    if (!format::admit(format::read(src,n),format::write(dst,cap),format::read(table,width),
                       format::out(consumed),format::out(written)) || width < 256) return false;
    std::size_t i = 0, out = 0;
    while (n-i >= 4 && cap-out >= 3) {
        unsigned a = table[src[i]], b = table[src[i+1]], c = table[src[i+2]], d = table[src[i+3]];
        if ((a|b|c|d) >= 64) break;
        dst[out++] = (a<<2) | (b>>4); dst[out++] = (b<<4) | (c>>2); dst[out++] = (c<<6) | d;
        i += 4;
    }
    unsigned bits = 0, value = 0;
    for (; i < n && table[src[i]] < 64; ++i) {
        value = (value<<6) | table[src[i]]; bits += 6;
        if (bits >= 8) { bits -= 8; if (out < cap) dst[out++] = value >> bits; }
    }
    *consumed = i; *written = out;
    return true;
}
