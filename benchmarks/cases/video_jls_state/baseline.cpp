// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using namespace video;
static bool fill32(byte *dst,size_t n,bool big,word value) {
    if (value>UINT32_MAX && n) return false;
    uint32_t pattern=value;
#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    if (big) pattern=__builtin_bswap32(pattern);
#else
    if (!big) pattern=__builtin_bswap32(pattern);
#endif
    for (size_t i=0;i<n/4;++i) std::memcpy(dst+4*i,&pattern,4);
    return n%4==0;
}
extern "C" bool cpp_video_jls_state(byte *a,size_t na,byte *b,size_t nb,byte *c,size_t nc,
                                     byte *counts,size_t nn,byte *runs,size_t nr,word big,word seed) {
    if (!admitted(write(a,na),write(b,nb),write(c,nc),write(counts,nn),write(runs,nr))) return false;
    if (!fill32(a,na,big,seed)||!fill32(counts,nn,big,1)) return false;
    if (nb) std::memset(b,0,nb);
    if (nc) std::memset(c,0,nc);
    if (nr) std::memset(runs,0,nr);
    return true;
}
