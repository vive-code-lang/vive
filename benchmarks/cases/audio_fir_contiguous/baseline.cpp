// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#pragma clang fp contract(off)
using B=std::uint8_t;using W=std::uint64_t;
extern "C" bool cpp_audio_fir_contiguous(const B *src,size_t n,const B *bank,size_t b,const B *schedule,size_t selections,
                                          B *out,size_t cap,W *count){
    if(selections!=1024||cap<512)return false;
    for(unsigned i=0;i<128;++i){
        std::uint32_t at,row;std::memcpy(&at,schedule+8*i,4);std::memcpy(&row,schedule+8*i+4,4);
        if(W(at)+128>n||W(row)+128>b)return false;
        std::array<float,8> acc{};
        for(unsigned tap=0;tap<32;++tap){
            float x,y;std::memcpy(&x,src+at+4*tap,4);std::memcpy(&y,bank+row+4*tap,4);
            acc[tap%8]=std::fma(x,y,acc[tap%8]);
        }
        for(unsigned j=0;j<4;++j)acc[j]+=acc[j+4];
        float left=acc[0]+acc[2],right=acc[1]+acc[3];
        volatile float discarded1=(acc[2]+acc[6])+left,discarded2=(acc[3]+acc[7])+left;
        (void)discarded1;(void)discarded2;
        float result=left+right;std::memcpy(out+4*i,&result,4);
    }
    *count=128;return true;
}
