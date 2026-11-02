// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
static constexpr byte model[]={
#include "model-tables.inc"
};
struct Range{
    const byte *p;size_t n;word pos;unsigned range,value;
    int bit(unsigned prob){
        if(range<128){
            unsigned shift=__builtin_clz(range)-24;
            if(pos+shift>8*n+7)return -1;
            size_t at=pos/8;unsigned pair=at<n?unsigned(p[at])<<8:0;if(at+1<n)pair+=p[at+1];
            value=(value<<shift)+((pair>>(16-pos%8-shift))&((1u<<shift)-1));range<<=shift;pos+=shift;
        }
        unsigned cut=1+((range-1)*prob>>8);int b=value>=cut;
        if(b){value-=cut;range-=cut;}else range=cut;
        range=(range+(value>>8))&255;value&=255;return b;
    }
    int literal(){int v=0;for(int j=0;j<8;++j){int b=bit(128);if(b<0)return -1;v=2*v+b;}return v;}
};
extern "C" bool cpp_video_vp8_model(const byte *p,size_t n,byte *cfg,size_t cap,word state,word key,word *next){
    unsigned range=(state>>8)&255;
    if(!admitted(read(p,n),write(cfg,cap),result(next))||cap<1184||key>1||!range)return false;
    Range r{p,n,state>>16,range,unsigned(state&255)};
    for(unsigned i=0;i<1056;++i){
        int replace=r.bit(model[i]);if(replace<0)return false;
        if(replace){int v=r.literal();if(v<0)return false;cfg[128+i]=v;}else if(key)cfg[128+i]=model[1056+i];
    }
    int skip=r.bit(128);if(skip<0)return false;cfg[7]=skip;
    if(skip){int pskip=r.literal();if(pskip<0)return false;cfg[8]=pskip;}
    *next=(r.pos<<16)+(r.range<<8)+r.value;return true;
}
