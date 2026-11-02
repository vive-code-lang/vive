// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#include <cstring>
using B=std::uint8_t;using W=std::uint64_t;
extern "C" bool cpp_audio_aes3(const B *src,size_t bytes,B *dst,size_t cap,W mode,W phase,W *out,W *next,W *kind){
    if(mode>2)return false;
    const unsigned bits=mode==0?16:24,channels=mode==0?2:6,lane=mode==0?2:4,stride=1+bits/4;
    bool pack=mode<2;size_t native=channels*lane,wire=channels/2*stride,group=pack?native:wire;
    size_t count=bytes/group,body=count*wire,size=pack?4+body:count*native;
    if(bytes%group||cap<size||(pack&&(phase>=192||body>65535)))return false;
    if(pack){std::uint32_t header=__builtin_bswap32((std::uint32_t(body)<<16)|((channels/2-1)<<14)|((bits-16)<<2));
        std::memcpy(dst,&header,4);dst+=4;}
    for(size_t f=0;f<count;++f){
        for(unsigned p=0;p<channels/2;++p){
            if(pack){
                std::uint32_t a=0,b=0;std::memcpy(&a,src,lane);std::memcpy(&b,src+lane,lane);src+=2*lane;
                a>>=lane*8-bits;b>>=lane*8-bits;
                W word=a|(W(b)<<(bits+4))|(phase==0?(W(1)<<(bits+3)):0);
                for(unsigned i=0;i<stride;++i){*dst++=__builtin_bitreverse8(B(word));word>>=8;}
            }else{
                W word=0;for(unsigned i=0;i<stride;++i)word|=W(__builtin_bitreverse8(*src++))<<(8*i);
                for(unsigned i=0;i<2;++i){std::uint32_t x=std::uint32_t(word<<(32-bits));std::memcpy(dst,&x,4);dst+=4;word>>=bits+4;}
            }
        }
        if(pack)phase=(phase+1)%192;
    }
    *out=size;*next=pack?phase:0;*kind=pack?0:32;return true;
}
