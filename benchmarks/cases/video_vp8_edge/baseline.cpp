// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;
extern "C" bool cpp_video_vp8_edge(const byte *src,size_t ns,byte *dst,size_t nd,word width,word height,word tile,word x,word y,word *count){
    if(!admitted(read(src,ns),write(dst,nd),result(count))||!width||width>21||!height||height>21||!tile||tile>21||
       x>65535||y>65535||ns<width*height||nd<tile*21)return false;
    int sx=int16_t(x),sy=int16_t(y),side=int(tile),w=int(width),h=int(height);
    int left=std::clamp(-sx,0,side),first=std::clamp(sx,0,w);
    int middle=std::min(w-first,side-left);
    for(int row=0;row<side;++row){
        const byte *source=src+std::clamp(sy+row,0,h-1)*w;byte *out=dst+row*21;
        std::fill_n(out,left,source[0]);std::memcpy(out+left,source+first,middle);
        std::fill_n(out+left+middle,side-left-middle,source[w-1]);
    }
    *count=tile*tile;return true;
}
