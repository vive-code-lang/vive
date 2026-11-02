// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
using B=std::uint8_t;using W=std::uint64_t;
using Edge=bool(*)(B*,size_t,B*,size_t,B*,size_t,W,W,W,W,W,W*);
struct Block {std::array<B,320> plane;std::array<B,136> coeff;std::array<B,58> taps;int origin,stride,mode;};
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    const auto kernel=reinterpret_cast<Edge>(symbol);
    const int side=settings.shape=="add4"?4:8;
    const int operation=settings.shape=="filter"?0:settings.shape=="filter-add"?2:1;
    require(settings.shape=="add4"||settings.shape=="add8"||settings.shape=="filter"||settings.shape=="filter-add","unknown intra edge shape");
    constexpr size_t batch=128;
    std::array<Block,batch> originals,slots;
    std::uint32_t state=0x264;
    auto random=[&]{state^=state<<13;state^=state>>17;state^=state<<5;return state;};
    auto call=[&](Block &b,size_t cap,W &out){
        return kernel(b.plane.data(),cap,b.coeff.data(),2*side*side,b.taps.data(),50,b.origin,b.stride,side,b.mode,operation,&out);
    };
    for(size_t i=0;i<batch;++i){
        auto &b=originals[i];b.stride=i&1?-32:32;b.mode=(i/2)%2;
        b.origin=4+(b.stride>0?32:32*side);
        for(auto &v:b.plane)v=random();
        for(auto &v:b.coeff)v=random();
        b.taps.fill(0xa5);
        auto expected=b, actual=b;
        for(int lane=0;lane<side;++lane){
            auto edge=[&](int k){k=std::clamp(k,0,side-1);return b.plane[b.mode?b.origin-1+k*b.stride:b.origin-b.stride+k];};
            int value=edge(lane);
            if(operation!=1){
                value=(2+edge(lane-1)+2*edge(lane)+edge(lane+1))/4;
                int slot=2*(b.mode?7-lane:9+lane);
                expected.taps[slot]=value;expected.taps[slot+1]=0;
            }
            for(int d=0;d<side;++d){
                int x=b.mode?d:lane,y=b.mode?lane:d;
                if(operation){
                    int k=2*(y*side+x);
                    value+=int(std::int16_t(b.coeff[k]+256*b.coeff[k+1]));
                    expected.coeff[k]=expected.coeff[k+1]=0;
                }
                expected.plane[b.origin+y*b.stride+x]=value;
            }
        }
        W count=0xfeed;
        require(call(actual,312,count)&&count==W(side*side)&&actual.plane==expected.plane&&
                actual.coeff==expected.coeff&&actual.taps==expected.taps,"intra edge block or cleared coefficients differ");
        count=0xfeed;
        require(!call(actual,side-1,count)&&count==0xfeed&&actual.plane==expected.plane&&
                actual.coeff==expected.coeff&&actual.taps==expected.taps,"short intra block changed state");
    }
    W checksum=0,elapsed=0;
    auto run=[&](W calls,bool timed){
        for(W first=0;first<calls;first+=batch){
            auto n=std::min<W>(calls-first,batch);
            for(size_t j=0;j<n;++j)slots[j]=originals[(settings.seed+first+j)%batch];
            auto start=std::chrono::steady_clock::now();
            for(size_t j=0;j<n;++j){
                W count;auto &b=slots[j];require(call(b,312,count),"intra edge block refused");checksum+=count+b.plane[b.origin];
            }
            if(timed)elapsed+=std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now()-start).count();
        }
    };
    run(std::min<W>(settings.calls,64),false);run(settings.calls,true);
    return {elapsed,checksum};
}
