// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#pragma clang fp contract(off)
using W=std::uint64_t;

static float scalar(const float *x,const float *c,unsigned frac){
    float a=0,b=0;
    for(unsigned i=0;i<32;++i){a+=x[i]*c[i];b+=x[i]*c[i+32];}
    return float(double(a)+(double(b-a)*(1.0/113.0))*frac);
}
static float fused(const float *x,const float *c,unsigned frac){
    std::array<float,8> a{},b{};
    for(unsigned i=0;i<32;++i){
        a[i%8]=std::fma(x[i],c[i],a[i%8]);
        b[i%8]=std::fma(x[i],c[i+32],b[i%8]);
    }
    const float scale=float(frac)*(1.0f/113.0f);
    std::array<float,4> lanes;
    for(unsigned i=0;i<4;++i){
        const float first=a[i]+a[i+4],second=b[i]+b[i+4];
        lanes[i]=std::fma(second-first,scale,first);
    }
    return (lanes[0]+lanes[2])+(lanes[1]+lanes[3]);
}
extern "C" bool cpp_audio_fir(const float *src,size_t n,const float *bank,size_t b,float *dst,size_t cap,
                              W profile,W *used,W *phase,W *fraction){
    if((profile!=0&&profile!=5)||n<640||b<384||cap<512)return false;
    unsigned consumed=0,index=0,frac=37;
    for(unsigned i=0;i<128;++i){
        const float *row=bank+32*index;
        dst[i]=profile==5?fused(src+consumed,row,frac):scalar(src+consumed,row,frac);
        index+=2;frac+=2;
        if(frac>=113){frac-=113;++index;}
        consumed+=index/2;index%=2;
    }
    *used=consumed;*phase=index;*fraction=frac;return true;
}
