// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cstddef>
#include <cstdint>
using W=std::uint64_t;using I=std::int64_t;using B=std::uint8_t;
namespace {
I load(const B *p,unsigned unit) {
    std::uint32_t raw=0;
    for(unsigned k=0;k<unit;++k)raw|=std::uint32_t(p[k])<<(8*k);
    const W sign=W(1)<<(8*unit-1);
    return I((W(raw)^sign)-sign);
}
}
extern "C" bool cpp_audio_flac_plan(const B *src,size_t len,W stride,W mode,W unit,W count,W width,
                                    W *kind,W *rice,W *lower,W *bits) {
    const W needed=mode<8 ? (mode+1)*unit : 2*unit;
    if(count==0||needed>len||(count>1&&stride>(len-needed)/(count-1)))return false;
    std::array<I,4> previous{};
    std::array<W,5> sums{};
    for(W i=0;i<count;++i){
        const B *p=src+i*stride;
        I x=load(p+(mode<8?mode*unit:0),unit);
        if(mode>=8){const I y=load(p+unit,unit);x=mode==8?x-y:(x+y)>>1;}
        for(unsigned order=0;order<5;++order){
            const W folded=x<0 ? W(-2*x-1) : W(2*x);
            if(i>=order) sums[order]=folded>0xfffffffeu ? W(1)<<63 : sums[order]+folded;
            if(order<4){const I last=previous[order];previous[order]=x;x-=last;}
        }
    }
    W best=8+count*width,choice=1,param=0;
    if(!sums[1]){best=8+width;choice=0;}
    else for(unsigned order=0;order<5&&order<count;++order){
        if(sums[order]>>63)continue;
        for(unsigned k=0;k<=(width<=17?14:30);++k){
            const W bound=18+order*width+(count-order)*(k+1)+(sums[order]>>k)+(k>14);
            if(bound<best){best=bound;choice=8+order;param=k;}
        }
    }
    *kind=choice;*rice=param;*bits=best;*lower=choice>=8&&param ? best-(count-(choice-8)-1) : best;
    return true;
}
