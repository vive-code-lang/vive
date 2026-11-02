// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using namespace video;
extern "C" bool cpp_video_nal_unpack(const byte *src,size_t n,byte *dst,size_t cap,byte *pos,size_t pc,word track,word *out) {
    if(!admitted(read(src,n),write(dst,cap),write(pos,pc),result(out)) || n>INT32_MAX) return false;
    size_t start=0, written=0, saved=0, i=0;
    auto copy=[&](size_t end){size_t len=end-start;if(len>cap-written)return false;
        if(len) std::memcpy(dst+written,src+start,len);written+=len;return true;};
    while(n-i>=3) {
        const auto *zero=static_cast<const byte*>(std::memchr(src+i,0,n-i-2));
        if(!zero) break;
        i=zero-src;
        if(src[i+1]!=0){i+=2;continue;}
        if(src[i+2]==1)break;
        if(src[i+2]!=3){++i;continue;}
        if(!copy(i+2))return false;
        i+=3;start=i;
        if(track){if(pc-saved<4)return false;auto v=written-1;
            for(int k=0;k<4;++k)pos[saved++]=v>>(k*8);}
    }
    if(!copy(n))return false;*out=written;return true;
}
