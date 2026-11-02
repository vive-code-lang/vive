// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <array>
using namespace video;
static uint32_t get32(const byte *p){return uint32_t(p[0])|(uint32_t(p[1])<<8)|(uint32_t(p[2])<<16)|(uint32_t(p[3])<<24);}
static void put32(byte *p,uint32_t value){for(int i=0;i<4;++i)p[i]=value>>(8*i);}
extern "C" bool cpp_video_cabac_refs(const byte *src,size_t n,byte *plan,size_t cap,word current,word picture,
                                       word is_long,word family,word *past,word *count){
    if(!admitted(read(src,n),write(plan,cap),result(past),result(count)))return false;
    size_t used=0,before=0;
    if(!family){
        if(n%4||n>128||cap<n/4)return false;
        struct Ref{int32_t poc;byte slot;};
        std::array<Ref,32> entries;size_t number=0;
        const int32_t center=int32_t(current);
        for(size_t i=0;i<n/4;++i){
            const int32_t v=int32_t(get32(src+4*i));
            if(v==INT32_MIN||(v==INT32_MAX&&v>center))continue;
            entries[number++]={v,byte(i)};
        }
        std::sort(entries.begin(),entries.begin()+number,[&](Ref a,Ref b){
            const bool left=a.poc<=center,right=b.poc<=center;
            if(left!=right)return left;
            if(a.poc!=b.poc)return left?a.poc>b.poc:a.poc<b.poc;
            return left?a.slot>b.slot:a.slot<b.slot;
        });
        for(size_t i=0;i<number;++i){
            if(i&&entries[i].poc==entries[i-1].poc)continue;
            plan[used++]=entries[i].slot;before+=entries[i].poc<=center;
        }
    }else{
        if(family!=1||!picture||picture>3||is_long>1||n%5||n/5>32||cap<(n/5)*(picture==3?10:20))return false;
        const size_t slots=n/5;
        size_t next[2]={0,0};
        while(next[0]<slots||next[1]<slots){
            for(int lane=0;lane<2;++lane){
                const unsigned parity=lane?(picture^3):picture;
                size_t &i=next[lane];
                while(i<slots&&!(src[5*i]&parity))++i;
                if(i==slots)continue;
                const word base=is_long?i:get32(src+5*i+1),id=parity==3?base:2*base+(lane==0);
                byte *dst=plan+10*used;dst[0]=i;dst[1]=parity;put32(dst+2,base);
                if(id>UINT32_MAX)return false;
                put32(dst+6,id);++i;++used;
            }
        }
    }
    *past=before;*count=used;
    return true;
}
