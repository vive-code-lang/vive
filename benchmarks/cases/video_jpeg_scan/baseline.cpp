// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using namespace video;
extern "C" bool cpp_video_jpeg_scan(const byte *src,size_t n,byte *dst,size_t cap,word ls,word *used,word *written) {
    if (!admitted(read(src,n),write(dst,cap),result(used),result(written)) ||
        cap<64 || n>cap-64 || ls>1) return false;
    size_t pos=0,out=0;
    unsigned carry=0,pending=0;
    auto copy=[&](size_t first,size_t end){
        if(!pending){
            if(end>first)std::memcpy(dst+out,src+first,end-first);
            out+=end-first;
        }else{
            const unsigned mask=(1u<<pending)-1;
            for(size_t i=first;i<end;++i){
                dst[out++]=(carry<<(8-pending)) | (src[i]>>pending);
                carry=src[i]&mask;
            }
        }
    };
    while(pos<n){
        const auto *hit=static_cast<const byte *>(std::memchr(src+pos,255,n-pos));
        if(!hit || hit+1==src+n){copy(pos,n);pos=n;break;}
        copy(pos,hit-src);pos=hit-src+1;
        byte tag;
        do {tag=src[pos++];} while(tag==255 && pos<n);
        if(ls ? tag<128 : tag==0){
            if(!ls){dst[out++]=255;continue;}
            carry=(carry<<15)|(0x7f80|tag);pending+=15;
            while(pending>=8){pending-=8;dst[out++]=carry>>pending;}
            carry&=(1u<<pending)-1;
        }else{
            if(tag<208||tag>215)pos-=2;
            break;
        }
    }
    if(pending)dst[out++]=carry<<(8-pending);
    std::memset(dst+out,0,64);
    *used=pos;*written=out;
    return true;
}
