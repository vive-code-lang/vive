// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "ranges.hpp"
using namespace video;
inline bool trace_control(const byte *src,size_t n,const byte *p,size_t count,byte *dst,size_t nd,word *next){
    if(!admitted(read(src,n),read(p,count),write(dst,nd),result(next))||!n||count>nd)return false;
    unsigned range=255,value=src[0];word pos=8;
    for(size_t i=0;i<count;++i){
        if(range<128){
            unsigned shift=__builtin_clz(range)-24;
            if(pos+shift>8*n+7)return false;
            size_t j=pos/8;unsigned pair=j<n?src[j]*256u:0u;
            if(j+1<n)pair+=src[j+1];
            value=(value<<shift)+((pair>>(16-(pos%8)-shift))&((1u<<shift)-1));range<<=shift;pos+=shift;
        }
        unsigned split=1+((range-1)*p[i]>>8),bit=value>=split;dst[i]=bit;
        if(bit){range-=split;value-=split;}else range=split;
        range=(range+(value>>8))&255;value&=255;
    }
    *next=(pos<<16)+(range<<8)+value;return true;
}
