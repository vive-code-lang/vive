// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,const B*,size_t,W,W,W,W,W*);auto run=reinterpret_cast<Fn>(symbol);
    std::string name(settings.shape);std::ifstream f(name+".bin",std::ios::binary),g(name+".score",std::ios::binary);
    std::vector<B> trace{std::istreambuf_iterator<char>(f),{}};std::array<std::uint32_t,2> expected;
    require(trace.size()>24&&bool(g.read(reinterpret_cast<char*>(expected.data()),8)),"missing WavPack encoder scoring input");
    auto u32=[](const B*p){return unsigned(p[0])|(unsigned(p[1])<<8)|(unsigned(p[2])<<16)|(unsigned(p[3])<<24);};
    size_t terms=u32(trace.data()),channels=1+u32(trace.data()+4),count=u32(trace.data()+16),bytes=4*count;
    require(trace.size()==24+160*terms+2*bytes*channels,"incomplete WavPack score block");
    const B *residual=trace.data()+24+80*terms;
    std::array<std::vector<B>,2> plane={std::vector<B>(bytes),std::vector<B>(bytes)};
    for(size_t i=0;i<count;++i)for(size_t c=0;c<channels;++c)std::copy_n(residual+4*(i*channels+c),4,plane[c].data()+4*i);
    W score=86;auto call=[&](size_t left,size_t right,W limit){return run(plane[0].data(),left,plane[1].data(),right,count,channels,limit,0,&score);};
    require(!call(bytes-1,bytes,expected[0])&&score==86,"short WavPack score plane admitted");
    if(channels==2)require(!call(bytes,bytes-1,expected[0])&&score==86,"short right WavPack plane admitted");
    require(call(bytes,bytes,expected[0])&&score==expected[1],"WavPack predictor-search score differs");
    auto first=u32(plane[0].data());std::uint32_t spike=0x7fffffff;std::memcpy(plane[0].data(),&spike,4);
    require(call(bytes,bytes,expected[0])&&score==0xffffffff,"WavPack did not prune high residual");std::memcpy(plane[0].data(),&first,4);
    return measure(settings,[&](W){call(bytes,bytes,expected[0]);return score;});
}
