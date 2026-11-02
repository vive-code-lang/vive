// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using video::byte;
using video::word;
template<class T> static T load(const byte *data, bool big) {
    T value;
    std::memcpy(&value, data, sizeof(value));
    if (big) {
        if constexpr (sizeof(T) == 2) value = __builtin_bswap16(value);
        if constexpr (sizeof(T) == 4) value = __builtin_bswap32(value);
        if constexpr (sizeof(T) == 8) value = __builtin_bswap64(value);
    }
    return value;
}
static double real(word bits) { double v; std::memcpy(&v,&bits,8); return v; }
static void store(byte *row, double v, bool big) {
    word bits; std::memcpy(&bits,&v,8); if(big) bits=__builtin_bswap64(bits); std::memcpy(row,&bits,8);
}
extern "C" bool cpp_ff_geq_integral_row(const byte *src, size_t ns, const byte *above, size_t na,
                                         byte *row, size_t nr, word element, word big) {
    if (!video::admitted(video::Span(src,ns,false),video::Span(above,na,false),video::Span(row,nr,true)) ||
        (element != 1 && element != 2 && element != 4) || nr % 8 || ns != (nr/8)*element ||
        (na && na != nr)) return false;
    double sum=0;
    for (size_t i=0;i<nr/8;++i) {
        double sample;
        if (element==1) sample=src[i];
        else if(element==2) sample=load<std::uint16_t>(src+2*i,big);
        else { const auto bits=load<std::uint32_t>(src+4*i,big); float f; std::memcpy(&f,&bits,4); sample=f; }
        sum+=sample;store(row+8*i,sum,big);
    }
    for(size_t i=0;i<na;i+=8) store(row+i,real(load<word>(row+i,big))+real(load<word>(above+i,big)),big);
    return true;
}
