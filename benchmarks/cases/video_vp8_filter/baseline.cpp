// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstdlib>
using namespace video;
static int signed_clip(int x){return std::clamp(x,-128,127);}
static void adjust(byte &p,int delta){p=std::clamp(p+delta,0,255);}
extern "C" bool cpp_video_vp8_filter(byte *img,size_t cap,word family,word vertical,word outer,word limit,word interior,word hev,word *written){
    unsigned length=family==3?8:16;
    if(!admitted(write(img,cap),result(written))||family>3||vertical>1||outer>1||limit>255||interior>255||hev>255||cap<length*8)return false;
    int stride=vertical?length:1,along=vertical?1:8;
    for(unsigned i=0;i<length;++i){
        byte *q=img+4*stride+i*along;int p0=q[-stride],p1=q[-2*stride],q0=q[0],q1=q[stride];
        if(2*std::abs(p0-q0)+(std::abs(p1-q1)>>1)>int(limit))continue;
        bool variance=std::abs(p1-p0)>int(hev)||std::abs(q1-q0)>int(hev);
        if(family){
            bool mask=true;
            for(int d=1;d<=3;++d)mask&=std::abs(q[-d*stride]-q[-(d+1)*stride])<=int(interior)&&std::abs(q[d*stride]-q[(d-1)*stride])<=int(interior);
            if(!mask)continue;
        }
        bool narrow=family==0||variance,include=narrow||outer;
        int a=signed_clip(3*(q0-p0)+(include?signed_clip(p1-q1):0));
        if(!narrow&&outer){
            for(int k=0;k<3;++k){int delta=((27-9*k)*a+63)>>7;adjust(q[-(k+1)*stride],delta);adjust(q[k*stride],-delta);}
        }else{
            int f1=signed_clip(a+4)>>3,f2=signed_clip(a+3)>>3;adjust(q[-stride],f2);adjust(q[0],-f1);
            if(!include){int delta=(f1+1)>>1;adjust(q[-2*stride],delta);adjust(q[stride],-delta);}
        }
    }
    *written=length;return true;
}
