// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <vector>
using Word=uint64_t;
struct Mapping{Word residual,range,count,bias,near,k,error,code;};
template<bool Encode>bench::Sample jls_mapping(void *symbol,const bench::Settings &settings){
    using E=bool(*)(Word,Word,Word,Word,Word,Word,Word*,Word*);using D=bool(*)(Word,Word,Word,Word,Word,Word*);
    std::vector<Mapping> rows;
    for(unsigned i=0;i<576;++i){
        int range=i%3==0?65536:2+2*((i*17)%128),bias=i%3==0?(i%2?-8:-7):int(-33+7*(i%6)),k=i%3,near=k==2;
        int e=1-range+(i*15749u)%(2*range-1);if(i%19==0)e=(i%2?-1:1)*(range/2);
        int norm=e<0?e+range:e;if(norm>=(range+1)/2)norm-=range;
        bool flipped=!near&&!k&&2*bias<=-16;int code=norm<0?-2*norm-1-flipped:2*norm+flipped;
        rows.push_back({Word(e),Word(range),16,Word(bias),Word(near),Word(k),Word(norm),Word(code)});
    }
    auto call=[&](const Mapping &r,Word &e,Word &code){
        if constexpr(Encode)return reinterpret_cast<E>(symbol)(r.residual,r.range,r.count,r.bias,r.near,r.k,&e,&code);
        return reinterpret_cast<D>(symbol)(r.code,r.count,r.bias,r.near,r.k,&e);
    };
    for(auto &r:rows){Word e=0xfeed,c=0xfeed;bench::require(call(r,e,c)&&e==r.error&&(!Encode||c==r.code),"JPEG-LS signed regular mapping differs");}
    Word e=0xfeed,c=0xfeed;
    if constexpr(Encode)bench::require(!reinterpret_cast<E>(symbol)(UINT64_MAX,0,16,0,0,0,&e,&c)&&e==0xfeed&&c==0xfeed,"invalid JPEG-LS range changed outputs");
    else{
        auto decode=reinterpret_cast<D>(symbol);bench::require(decode(UINT64_MAX,16,0,0,0,&e)&&e==0&&decode(UINT64_MAX,16,Word(-8),0,0,&e)&&e==UINT64_MAX,
            "signed JPEG-LS raw boundary differs");
    }
    return bench::measure(settings,[&](Word i){Word a,b=0;bench::require(call(rows[(i+settings.seed)%rows.size()],a,b),"JPEG-LS mapping refused");return a+b;});
}
