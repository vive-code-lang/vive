// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#include <cstring>
using W=std::uint64_t;using B=std::uint8_t;
extern "C" bool cpp_audio_pcm_endian(const B *src,size_t n,B *dst,size_t cap,W unit,W *written){
    if((unit!=4&&unit!=8)||n%unit||cap<n)return false;
    if(unit==4){
        for(size_t i=0;i<n;i+=4){std::uint32_t x;std::memcpy(&x,src+i,4);x=__builtin_bswap32(x);std::memcpy(dst+i,&x,4);}
    }else{
        for(size_t i=0;i<n;i+=8){std::uint64_t x;std::memcpy(&x,src+i,8);x=__builtin_bswap64(x);std::memcpy(dst+i,&x,8);}
    }
    *written=n;return true;
}
