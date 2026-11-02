// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
using W=std::uint64_t;using B=std::uint8_t;
extern "C" bool cpp_audio_wv_clip(const B *src,size_t n,B *dst,size_t cap,W hybrid,W minimum,W maximum,W declared,W post){
    if(n>cap||n%4)return false;
    const auto low=std::int32_t(minimum)>>declared,high=std::int32_t(maximum)>>declared;
    for(size_t i=0;i<n;i+=4){
        auto x=std::int32_t(std::uint32_t(src[i])|(std::uint32_t(src[i+1])<<8)|(std::uint32_t(src[i+2])<<16)|(std::uint32_t(src[i+3])<<24));
        auto value=std::uint32_t(hybrid?std::clamp(x,low,high):x)<<post;
        for(unsigned b=0;b<4;++b)dst[i+b]=B(value>>(b*8));
    }
    return true;
}
