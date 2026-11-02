// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "ranges.hpp"
namespace vp8 {
using namespace video;
static constexpr byte mode_tables[]={
#include "mode-table.inc"
};
struct Reader{
    const byte *src;size_t size;uint32_t high,count,code;size_t pos=0;
    unsigned bit(unsigned probability){
        unsigned shift=__builtin_clz(high)-24;
        high<<=shift;code<<=shift;count+=shift;
        if(count>=16&&pos<size){
            count-=16;code|=uint32_t(256*src[pos]+src[pos+1])<<count;pos+=2;
        }
        uint32_t low=1+((high-1)*probability>>8),threshold=low<<16;
        if(code<threshold){high=low;return 0;}
        high-=low;code-=threshold;return 1;
    }
    void publish(word *range,word *progress,unsigned value,unsigned bits){
        *range=(word(code)<<32)+count;*progress=(word(pos)<<(8+bits))+(word(value)<<8)+high;
    }
    unsigned magnitude(const byte *p){
        static constexpr byte tree[]={4,6,18,5,19,20,7,8,21,22,9,10,23,24,25,26};
        static constexpr byte probabilities[]={159,165,145,173,148,140,176,155,140,135,180,157,141,134,130,254,254,243,230,196,177,153,140,133,130,129};
        static constexpr byte offsets[]={0,1,3,6,10,15,26},base[]={5,7,11,19,35,67};
        unsigned node=3;
        while(node<16)node=tree[2*(node-3)+bit(p[node])];
        if(node<=20)return node-16;
        unsigned cat=node-21,extra=0;
        for(int i=offsets[cat];i<offsets[cat+1];++i)extra=2*extra+bit(probabilities[i]);
        return base[cat]+extra;
    }
    unsigned tokens(const byte *probs,byte *dst,unsigned first,unsigned ctx,unsigned dc,unsigned ac){
        static constexpr byte zigzag[]={0,1,4,8,5,2,3,6,9,12,13,10,7,11,14,15};
        unsigned i=first;const byte *p=probs+33*i+11*ctx;
        if(!bit(p[0]))return 0;
        while(i<16){
            if(!bit(p[1])){++i;if(i==16)break;p=probs+33*i;continue;}
            unsigned level=bit(p[2])?magnitude(p):1;
            int value=level*(i?ac:dc);if(bit(128))value=-value;
            unsigned k=2*zigzag[i++];dst[k]=value;dst[k+1]=value>>8;
            if(i==16)break;
            p=probs+33*i+11*(level==1?1:2);
            if(!bit(p[0]))break;
        }
        return i;
    }
    bool modes(byte *dst,byte *top,byte *left,bool key){
        for(unsigned i=0;i<16;++i){
            unsigned x=i%4,y=i/4;
            if(key&&(top[x]>=10||left[y]>=10))return false;
            const byte *p=mode_tables+(key?9*(10*top[x]+left[y]):900);
            int node=0;
            do{node=int8_t(mode_tables[909+2*node+bit(p[node])]);}while(node>0);
            dst[i]=-node;if(key)top[x]=left[y]=dst[i];
        }
        return true;
    }
    unsigned motion(const byte *p){
        unsigned value;
        if(!bit(p[0])){
            unsigned a=bit(p[2]),j=3+3*a,b=bit(p[j]);value=4*a+2*b+bit(p[j+1+b]);
        }else{
            value=0;for(unsigned i=0;i<3;++i)value|=bit(p[9+i])<<i;
            for(int i=9;i>=4;--i)value|=bit(p[9+i])<<i;
            value|=(value<16?1:bit(p[12]))<<3;
        }
        return value&&bit(p[1])?(-value)&65535:value;
    }
};
inline bool cursor(size_t size,word high,word count,word code){return size%2==0&&high>=1&&high<=255&&count<=15&&code<=UINT32_MAX;}
}
