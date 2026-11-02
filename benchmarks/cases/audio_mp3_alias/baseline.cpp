// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#include <cstring>
#pragma clang fp contract(off)
using B=std::uint8_t;using W=std::uint64_t;
namespace {
constexpr std::uint32_t coeff[]={0x3f5b84a8,0xbf03b5ff,0x3f61b9d8,0xbef186db,0x3f731add,0xbea07303,0x3f7bba81,0xbe3a4774,
                                0x3f7eda41,0xbdc1b01d,0x3f7fc8fd,0xbd27cb87,0x3f7ff965,0xbc68a11d,0x3f7fff8d,0xbb727b46};
float f32(std::uint32_t bits){float x;std::memcpy(&x,&bits,4);return x;}
float load(const B *p,bool big){std::uint32_t x;std::memcpy(&x,p,4);return f32(big?__builtin_bswap32(x):x);}
void store(B *p,float value,bool big){std::uint32_t x;std::memcpy(&x,&value,4);if(big)x=__builtin_bswap32(x);std::memcpy(p,&x,4);}
}
extern "C" bool cpp_audio_mp3_alias(B *hybrid,size_t n,B *scratch,size_t cap,W block,W mixed,W big,W *out){
    if(block>3||mixed>1||big>1||n<2304)return false;
    unsigned bands=block==2?unsigned(mixed):31;
    if(cap<64*bands)return false;
    for(unsigned band=0;band<bands;++band){
        unsigned base=18*(band+1);
        for(unsigned j=0;j<8;++j){
            const float x=load(hybrid+4*(base-j-1),big),y=load(hybrid+4*(base+j),big);
            const float c=f32(coeff[2*j]),s=f32(coeff[2*j+1]);
            const float lo=x*c-y*s,hi=x*s+y*c;
            store(scratch+64*band+8*j,lo,false);store(scratch+64*band+8*j+4,hi,false);
            store(hybrid+4*(base-j-1),lo,big);store(hybrid+4*(base+j),hi,big);
        }
    }
    *out=bands;return true;
}
