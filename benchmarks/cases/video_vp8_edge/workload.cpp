// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Tile{std::array<B,8> h;std::array<B,441> src,expected;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W,W*);auto fn=reinterpret_cast<Fn>(symbol);std::vector<Tile> rows;
    std::ifstream in("tiles.bin",std::ios::binary);Tile r;unsigned side=std::stoul(std::string(settings.shape.substr(4)));
    while(in.read(reinterpret_cast<char*>(&r),sizeof r))if(r.h[0]==side)rows.push_back(r);
    require(rows.size()==16,"incomplete stock VP8 emulated edge cohort");std::array<B,445> dst;
    auto call=[&](const Tile &t,size_t ns,size_t nd,W *count){auto &h=t.h;
        return fn(t.src.data(),ns,dst.data(),nd,h[1],h[2],h[0],h[4]+256*h[5],h[6]+256*h[7],count);};
    for(auto &t:rows){
        dst.fill(0xa5);W n=0xfeed;size_t ns=t.h[1]*t.h[2],nd=side*21;
        require(call(t,ns,nd,&n)&&n==side*side&&std::equal(t.expected.begin(),t.expected.end(),dst.begin())&&dst[441]==0xa5,"stock VP8 reference edge differs");
        dst.fill(0xa5);auto old=dst;n=0xfeed;
        require(!call(t,ns-1,nd,&n)&&dst==old&&n==0xfeed&&!call(t,ns,nd-1,&n)&&dst==old&&n==0xfeed,"short VP8 edge window changed state");
    }
    return measure(settings,[&](W i){auto &t=rows[(i+settings.seed)%rows.size()];W n;
        require(call(t,t.h[1]*t.h[2],side*21,&n),"VP8 edge window refused");return n+dst[side*21-21];});
}
