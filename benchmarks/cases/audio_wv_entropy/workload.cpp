// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,B*,size_t,W,W,W,W*,W*,W*);
    auto run=reinterpret_cast<Fn>(symbol);
    auto read=[](std::string name){std::ifstream file(name,std::ios::binary);return std::vector<B>{std::istreambuf_iterator<char>(file),{}};};
    const auto wire=read(std::string(settings.shape)+".entropy"),predict=read(std::string(settings.shape)+".bin");
    auto u32=[](const B *p){return unsigned(p[0])|(unsigned(p[1])<<8)|(unsigned(p[2])<<16)|(unsigned(p[3])<<24);};
    require(wire.size()>224&&predict.size()>=24,"missing entropy history");
    const size_t length=u32(wire.data()),want_cursor=u32(wire.data()+4),terms=u32(predict.data()),stereo=u32(predict.data()+4);
    const size_t count=u32(predict.data()+16)*(1+stereo);
    require(wire.size()==224+length&&predict.size()==24+160*terms+8*count,"incomplete entropy trace");
    const B *initial=wire.data()+20,*final=initial+68,*partial=final+68,*data=partial+68,*expected=predict.data()+24+80*terms;
    const bool hybrid=settings.shape=="hybrid";
    std::array<B,68> state;std::copy_n(initial,68,state.begin());
    std::vector<B> out(4*count+1,0xa7);W completed=91,cursor=91,status=91;
    auto call=[&](size_t bytes,size_t state_size,size_t capacity){return run(data,bytes,state.data(),state_size,out.data(),capacity,count,stereo,hybrid,&completed,&cursor,&status);};
    require(!call(length,67,4*count)&&!call(length,68,4*count-1)&&completed==91&&cursor==91&&status==91,"invalid entropy view admitted");
    require(call(0,68,4*count)&&completed==0&&cursor==0&&status==3,"physical EOF not reported");
    require(std::equal(state.begin(),state.end(),initial)&&std::all_of(out.begin(),out.end(),[](B x){return x==0xa7;}),"empty entropy stream wrote data");
    require(call(length/2,68,4*count)&&completed==u32(wire.data()+8)&&cursor==u32(wire.data()+12)&&status==u32(wire.data()+16),"short WavPack block published wrong cursor or status");
    require(std::equal(state.begin(),state.end(),partial)&&std::equal(out.begin(),out.begin()+4*completed,expected)
            &&std::all_of(out.begin()+4*completed,out.end(),[](B x){return x==0xa7;}),"short WavPack block published wrong history or residual prefix");
    std::copy_n(initial,68,state.begin());
    require(call(length,68,4*count)&&completed==count&&cursor==want_cursor&&status==0,"WavPack completion or cursor differs");
    require(std::equal(state.begin(),state.end(),final)&&std::equal(out.begin(),out.begin()+4*count,expected)&&out.back()==0xa7,"WavPack medians or residuals differ");
    return measure(settings,[&](W i){std::copy_n(initial,68,state.begin());call(length,68,4*count);return cursor+out[(i+settings.seed)%(4*count)]+state[i%68];});
}
