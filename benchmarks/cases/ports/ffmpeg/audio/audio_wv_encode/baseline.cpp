// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#include <cstring>
using B=std::uint8_t;using U=std::uint32_t;using W=std::uint64_t;
extern "C" const B audio_wv_log[256];
extern "C" bool cpp_audio_wv_encode(const B *left,size_t nl,const B *right,size_t nr,W count,W channels,W limit,W big,W *score){
    if(count>0x7fffffff||nl<count*4||(channels!=1&&channels!=2)||(channels==2&&nr<count*4))return false;
    U sum=0;
    for(size_t i=0;i<count;++i)for(W c=0;c<channels;++c){
        U x;std::memcpy(&x,(c?right:left)+4*i,4);if(big)x=__builtin_bswap32(x);
        if(x>>31)x=U(0)-x;
        unsigned bits=x?32-unsigned(__builtin_clz(x)):0;
        U rounded=x+(x>>9),idx=bits<9?rounded<<(9-bits):rounded>>(bits-9);
        U cost=bits*256+audio_wv_log[idx&255];sum+=cost;
        if(rounded>=256&&U(limit)&&cost>=U(limit)){*score=0xffffffff;return true;}
    }
    *score=sum;return true;
}
