// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <array>
#include <cstring>
using namespace video;
static int read16(const byte *p){return int16_t(unsigned(p[0])+256u*p[1]);}
static void put16(byte *p,int v){p[0]=v;p[1]=v>>8;}
static std::array<int,4> transform(int a,int b,int c,int d,bool walsh){
    if(walsh)return {a+d+b+c,a-d+b-c,a+d-b-c,a-d-b+c};
    const int q=a-c,p=a+c;
    const int r=(b*35468>>16)-d-(d*20091>>16),s=b+(b*20091>>16)+(d*35468>>16);
    return {p+s,q+r,q-r,p-s};
}
extern "C" bool cpp_video_vp8_transform(byte *image,size_t ni,byte *coeff,size_t nc,word walsh,word dc,
                                          word reverse,word *out){
    if(!admitted(write(image,ni),write(coeff,nc),result(out))||walsh>1||dc>1||reverse>1||nc<32||ni<(walsh?512:104))return false;
    int values[16],round=walsh?3:4;
    if(dc){
        std::fill_n(values,16,(read16(coeff)+round)>>3);coeff[0]=coeff[1]=0;
    }else{
        for(int x=0;x<4;++x){
            auto col=transform(read16(coeff+2*x),read16(coeff+2*x+8),read16(coeff+2*x+16),read16(coeff+2*x+24),walsh);
            for(int y=0;y<4;++y)values[4*y+x]=int16_t(col[y]);
        }
        for(int y=0;y<4;++y){
            int *v=values+4*y;
            auto row=transform(v[0],v[1],v[2],v[3],walsh);
            for(int x=0;x<4;++x)v[x]=int16_t((row[x]+round)>>3);
        }
        std::memset(coeff,0,32);
    }
    for(int i=0;i<16;++i){
        if(walsh)put16(image+32*i,values[i]);
        else{int at=4+32*(reverse?3-i/4:i/4)+i%4;image[at]=std::clamp(image[at]+values[i],0,255);}
    }
    *out=16;return true;
}
