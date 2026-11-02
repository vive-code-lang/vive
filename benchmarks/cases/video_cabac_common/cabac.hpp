// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
namespace cabac {
using namespace video;
inline uint32_t load32(const byte *p){return uint32_t(p[0])|(uint32_t(p[1])<<8)|(uint32_t(p[2])<<16)|(uint32_t(p[3])<<24);}
inline void store32(byte *p,uint32_t v){for(unsigned i=0;i<4;++i)p[i]=v>>(8*i);}
struct Reader {
    const byte *src;size_t size;const byte *table;byte *states;
    uint32_t low,range;word pos;
    bool refill(unsigned shift) {
        if(pos>size||size-pos<2)return false;
        const uint32_t pair=256*src[pos]+src[pos+1];
        low+=(2*pair-65535u)<<shift;pos+=2;
        return true;
    }
    bool regular(unsigned index,int &bit) {
        const unsigned state=states[index];
        if(state>=128)return false;
        const unsigned lps=table[512+2*(range&192)+state];
        range-=lps;bit=state&1;
        unsigned shift;
        if(low>(range<<17)){
            low-=range<<17;range=lps;shift=table[range];bit^=1;
            states[index]=table[1024+127-state];
        }else{
            shift=range<256;states[index]=table[1024+128+state];
        }
        range<<=shift;low<<=shift;
        if(low&65535)return true;
        if(!low)return false;
        unsigned zeros=__builtin_ctz(low);
        return zeros<=23&&refill(zeros-16);
    }
    bool bypass(int &bit) {
        low<<=1;
        if(!(low&65535)&&!refill(0))return false;
        const uint32_t cut=range<<17;
        bit=low>=cut;
        if(bit)low-=cut;
        return true;
    }
    bool terminate(bool &end) {
        range-=2;end=low>=(range<<17);
        if(end)return true;
        if(range<256){range<<=1;low<<=1;}
        return (low&65535)||refill(0);
    }
    bool level(unsigned &node,int &value) {
        int bit;
        if(!regular(247+(node<4?node+1:0),bit))return false;
        if(!bit){
            value=1;
            if(node<3)++node;
        }else{
            const unsigned context=247+(node<4?5:std::min(node+2,9u));
            node=node<4?4:std::min(node+1,7u);
            for(value=2;value<15;++value){if(!regular(context,bit))return false;if(!bit)break;}
            if(value==15){
                unsigned k=0;
                for(;;){if(!bypass(bit))return false;if(!bit||k==23)break;++k;}
                value=1;
                while(k--){if(!bypass(bit))return false;value=2*value+bit;}
                value+=14;
            }
        }
        if(!bypass(bit))return false;
        if(bit)value=-value;
        return true;
    }
    bool block(const byte *scan,const byte *factors,byte *coeff,byte *order,unsigned field,unsigned wide,
               unsigned cbf,unsigned &count){
        int flag;
        if(!regular(cbf,flag))return false;
        count=0;
        if(!flag)return true;
        const unsigned sig=field?306:134,last=field?367:195;
        for(unsigned i=0;i<16;++i){
            if(i<15){if(!regular(sig+i,flag))return false;if(!flag)continue;}
            order[count++]=i;
            if(i<15){if(!regular(last+i,flag))return false;if(flag)break;}
        }
        unsigned node=0;
        for(unsigned i=count;i>0;--i){
            int value;
            if(!level(node,value))return false;
            const unsigned j=scan[order[i-1]];
            if(j>=16)return false;
            uint32_t scaled=uint32_t(value)*load32(factors+4*j)+32;
            int32_t v=int32_t(scaled)>>6;
            byte *dst=coeff+(wide?4:2)*j;
            dst[0]=v;dst[1]=v>>8;
            if(wide){dst[2]=v>>16;dst[3]=v>>24;}
        }
        return true;
    }
};
}
