// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using namespace video;
extern "C" bool cpp_video_fieldorder(const byte *src,size_t sn,byte *dst,size_t dn,word base,word stride,
                                       word width,word h,word up,word inplace,word *done) {
    if(!admitted(read(src,sn),write(dst,dn),result(done)) || inplace>1)return false;
    const byte *from=inplace?dst:src;
    const size_t extent=inplace?dn:sn;
    for(word step=0;step<h;++step){
        word to=0,source=0;
        if(h>=3){
            to=up?step:h-1-step;
            source=up?(to+1<h?to+1:to-2):(to?to-1:2);
        }
        const word a=base+source*stride,b=base+to*stride;
        if(a>extent||b>dn||width>extent-a||width>dn-b)return false;
        if(width){
            if(inplace)std::memmove(dst+b,from+a,width);
            else std::memcpy(dst+b,from+a,width);
        }
    }
    *done=h;
    return true;
}
