// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t; using W=std::uint64_t;
using Fn=bool(*)(const B*,size_t,B*,size_t,B*,size_t,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings &s){
    auto fn=reinterpret_cast<Fn>(ptr);bool track=s.shape=="tracked";
    std::array<std::array<B,8192>,8> inputs;
    std::array<B,8192> dst;std::array<B,160> positions;
    std::uint32_t r=264;
    for(auto &src:inputs){
        std::vector<B> expected;std::array<B,160> skips{};
        for(int i=0;i<40;++i){src[4*i]=src[4*i+1]=src[4*i+3]=0;src[4*i+2]=3;
            expected.insert(expected.end(),{0,0,0});skips[4*i]=(3*i+1);}
        for(size_t i=160;i<src.size();++i){r=1664525*r+1013904223;src[i]=5+(r>>16)%251;expected.push_back(src[i]);}
        dst.fill(0xa5);positions.fill(0xa5);auto wanted=dst;std::copy(expected.begin(),expected.end(),wanted.begin());
        if(!track)skips.fill(0xa5);W out=0xbeef;
        require(fn(src.data(),src.size(),dst.data(),expected.size(),positions.data(),positions.size(),track,&out)
                && out==expected.size() && dst==wanted && positions==skips,"RBSP or skipped positions differ");
        dst.fill(0xa5);positions.fill(0xa5);out=0xbeef;
        require(!fn(src.data(),src.size(),dst.data(),1,positions.data(),positions.size(),track,&out) && out==0xbeef
                && std::all_of(dst.begin(),dst.end(),[](B v){return v==0xa5;}),"short first run changed state");
    }
    return measure(s,[&](W i){const auto &src=inputs[(s.seed+i)%inputs.size()];W out;
        require(fn(src.data(),src.size(),dst.data(),8152,positions.data(),positions.size(),track,&out),"RBSP refused");
        return out+dst[i%8152];});
}
