// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <vector>
using Byte=uint8_t;using Word=uint64_t;
struct Trace{std::array<Byte,32> data,prob,expected;Word state;};
inline Word trace_oracle(const Byte *src,size_t n,const Byte *p,size_t count,Byte *out){
    if(!n)return 0;
    Word pos=8;unsigned low=0,high=255,code=src[0];
    for(size_t i=0;i<count;++i){
        while(high-low<128){
            if(pos>=8*n+7)return 0;
            code=2*(code-low)+(pos<8*n?((src[pos/8]>>(7-pos%8))&1):0);
            high=2*(high-low);low=0;++pos;
        }
        unsigned cut=low+1+((high-low-1)*p[i]>>8);
        if(code<cut){out[i]=0;high=cut;}else{out[i]=1;low=cut;}
        // The packed format permits a 0xff carry into the interval byte.
        unsigned range=high-low,value=code-low;
        range=(range+(value>>8))&255;low=0;high=range;code=value&255;
    }
    return (pos<<16)+(Word(high-low)<<8)+(code-low);
}
inline bench::Sample trace_exercise(void *symbol,const bench::Settings &settings){
    using Fn=bool(*)(const Byte*,size_t,const Byte*,size_t,Byte*,size_t,Word*);
    auto fn=reinterpret_cast<Fn>(symbol);std::vector<Trace> rows;
    constexpr Byte patterns[]={0,255,0x55,0xaa},probs[]={0,1,17,127,128,250,254,255};
    uint32_t data_rng=91;
    for(unsigned family=0;family<24;++family)for(unsigned arm=0;arm<9;++arm){
        Trace t;uint32_t p_rng=0xd1e5a7;
        for(size_t i=0;i<32;++i){
            data_rng=data_rng*1664525+1013904223;t.data[i]=family<4?patterns[family]:data_rng>>24;
            p_rng=p_rng*1664525+1013904223;t.prob[i]=arm<8?probs[arm]:p_rng>>24;
        }
        if(family>=8)t.data[0]=255;
        t.state=trace_oracle(t.data.data(),32,t.prob.data(),32,t.expected.data());
        bench::require(t.state!=0,"unexpected exhausted VP8 trace");rows.push_back(t);
    }
    std::array<Byte,36> dst;
    for(auto &t:rows){
        dst.fill(0xa5);Word next=0xfeed;
        bench::require(fn(t.data.data(),32,t.prob.data(),32,dst.data(),32,&next)&&next==t.state&&
            std::equal(t.expected.begin(),t.expected.end(),dst.begin())&&dst[32]==0xa5,"VP8 trace bits or final cursor differ");
        dst.fill(0xa5);next=0xfeed;
        bench::require(!fn(t.data.data(),32,t.prob.data(),32,dst.data(),31,&next)&&next==0xfeed&&
            std::all_of(dst.begin(),dst.end(),[](auto b){return b==0xa5;}),"short VP8 symbol destination changed");
    }
    std::array<Byte,32> p;p.fill(128);std::array<Byte,36> expected;expected.fill(0xa5);dst.fill(0xa5);Word next=0xfeed;
    Byte end=0xff;bench::require(trace_oracle(&end,1,p.data(),32,expected.data())==0,"missing VP8 partition exhaustion");
    bench::require(!fn(&end,1,p.data(),32,dst.data(),32,&next)&&dst==expected&&next==0xfeed,"VP8 exhausted cursor or partial trace differs");
    return bench::measure(settings,[&](Word i){const auto &t=rows[(i+settings.seed)%rows.size()];Word n;
        bench::require(fn(t.data.data(),32,t.prob.data(),32,dst.data(),32,&n),"VP8 range replay refused");return n+dst[31];});
}
