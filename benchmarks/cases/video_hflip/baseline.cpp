// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;
extern "C" bool cpp_video_hflip(const byte *src,size_t n,byte *dst,size_t cap,word pixels,word u,word *out){
    if(!admitted(read(src,n),write(dst,cap),result(out)) || (u!=1&&u!=3) || pixels>std::min(n,cap)/u)return false;
    if(pixels){
        if(u==1)std::reverse_copy(src,src+pixels,dst);
        else for(size_t i=0;i<pixels;++i)std::memcpy(dst+3*i,src+3*(pixels-i-1),3);
    }
    *out=pixels*u;return true;
}
