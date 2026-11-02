// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>
#pragma clang fp contract(off)
using W=std::uint64_t;
extern "C" bool cpp_audio_mp3_window(const float *history,size_t nh,const float *dct,size_t nd,
    const float *win,size_t nw,float *out,size_t cap,W path,W dither,W *produced){
    if(nh<2048||nd<128||nw<3072||cap<128||path>2||(path==0&&dither>0xffffffff))return false;
    auto sample=[&](unsigned i){return i<32?dct[i]:history[i];};
    auto dot=[&](unsigned p,unsigned w,unsigned stride,bool subtract,float sum){
        for(unsigned k=0;k<8;++k){float product=sample(p+64*k)*win[w+stride*k];sum=subtract?sum-product:sum+product;}return sum;
    };
    if(path==0){
        float a=dot(16,0,64,false,float(std::int32_t(dither)));
        out[0]=dot(48,32,64,true,a);
    }else{
        float a=dot(16,0,64,true,0.0f);
        float b=dot(48,32,64,false,a);
        out[0]=path==1?0.0f-b:-b;
    }
    for(unsigned i=1;i<16;++i){
        if(path==0){
            float a=dot(16+i,i,64,false,0),b=dot(16+i,32-i,64,true,0);
            out[i]=dot(48-i,32+i,64,true,a);
            out[32-i]=0.0f+dot(48-i,64-i,64,true,b);
        }else{
            float a=0,b=0,c=0,d=0;
            for(unsigned k=0;k<8;++k){
                float x=sample(16+i+64*k),y=sample(48-i+64*k);
                a-=x*win[i+64*k];c-=x*win[512+i+16*k];
                b-=y*win[64-i+64*k];d-=y*win[656-i+16*k];
            }
            out[i]=d-a;out[32-i]=b+c;
        }
    }
    out[16]=dot(32,48,64,true,0);*produced=32;return true;
}
