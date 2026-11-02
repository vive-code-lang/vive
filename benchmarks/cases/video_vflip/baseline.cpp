// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using namespace video;
extern "C" bool cpp_video_vflip(const byte *src,size_t sn,byte *dst,size_t dn,word origin,word stride,
                                 word out,word pitch,word width,word rows,word *written){
    if(!admitted(read(src,sn),write(dst,dn),result(written)) || rows%2)return false;
    for(word y=0;y<rows;++y){
        const word a=origin+y*stride,b=out+(rows-2-(y&~word(1))+(y&1))*pitch;
        if(a>sn||b>dn||width>sn-a||width>dn-b)return false;
        if(width)std::memcpy(dst+b,src+a,width);
    }
    *written=rows;return true;
}
