#include "views.hpp"
using Byte = std::uint8_t; using Word = std::uint64_t;

extern "C" bool cpp_periodic(const Byte *src, std::size_t n, Byte *dst, std::size_t cap,
                             Word mode, Word start, Word stop, Word *out) {
    if (!format::admit(format::read(src,n),format::write(dst,cap),format::out(out))) return false;
    Word sum = 0, i = (mode == 0 || mode == 2) ? start : 0;
    while (i < stop) {
        if (!mode) {
            i += 3;
            Word j = i&3;
            if (j >= n || j >= cap) return false;
            dst[j] = src[j]; sum += src[j];
        } else if (mode == 1) {
            if (i >= n) return false;
            Word digit = src[i]&7, mapped = (digit > 3 ? 12^digit : digit+80)+(i&3);
            if (digit == 2) { if (stop >= cap) return false; dst[stop] = mapped; }
            if (i >= cap) return false;
            dst[i++] = mapped;
        } else {
            Word j = i>>1;
            if (j >= n || i >= cap) return false;
            Word value = src[j];
            if (mode != 2) value = (j+1 >= (start ? start : n)) ? value^99 : value+1;
            value += i&3; dst[i] = value;
            sum += value; i += 3;
        }
    }
    *out = mode == 0 || mode == 2 ? sum : i;
    return true;
}
