// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#include <cstring>
using B=std::uint8_t;using W=std::uint64_t;
namespace {
template<class T>T get(const B *p){T x;std::memcpy(&x,p,sizeof(T));return x;}
template<class T>void put(B *p,T x){std::memcpy(p,&x,sizeof(T));}
}
extern "C" bool cpp_audio_pcm_maps(const B *src,size_t bytes,B *dst,size_t cap,W mode,W *written){
    constexpr unsigned input[]={1,2,2,2,4,2,3},output[]={1,2,2,2,4,3,2};
    if(mode>=7||bytes%input[mode])return false;
    size_t count=bytes/input[mode],size=count*output[mode];if(size>cap)return false;
    switch(mode){
    case 0: for(size_t i=0;i<count;++i)dst[i]=src[i]^128;break;
    case 1: std::memcpy(dst,src,bytes);break;
    case 2:
    case 3: {const unsigned bias=mode==3?0x8000:0;
        for(size_t i=0;i<count;++i)put(dst+2*i,__builtin_bswap16(get<std::uint16_t>(src+2*i)^bias));break;}
    case 4: for(size_t i=0;i<count;++i)put(dst+4*i,__builtin_bswap32(get<std::uint32_t>(src+4*i)^0x80000000u));break;
    case 5: for(size_t i=0;i<count;++i){unsigned x=unsigned(__builtin_bitreverse16(get<std::uint16_t>(src+2*i)))<<4;
                dst[3*i]=B(x>>16);dst[3*i+1]=B(x>>8);dst[3*i+2]=B(x);}break;
    case 6: for(size_t i=0;i<count;++i){const B *p=src+3*i;unsigned x=(unsigned(p[0])<<16)|(unsigned(p[1])<<8)|p[2];
                put(dst+2*i,__builtin_bitreverse16(std::uint16_t(x>>4)));}break;
    }
    *written=size;return true;
}
