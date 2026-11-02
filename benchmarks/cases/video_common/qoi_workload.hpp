#pragma once
#include "bench.hpp"
#include <fstream>
#include <vector>
using QB=std::uint8_t;using QW=std::uint64_t;
inline std::vector<QB> qoi_read(const std::string& p){std::ifstream f(p,std::ios::binary);bench::require(f.good(),"QOI fixture missing");return {std::istreambuf_iterator<char>(f),{}};}
template<bool encode> bench::Sample qoi_exercise(void *ptr,const bench::Settings&s){
    auto raw=qoi_read(std::string(s.shape)+".rgba"),wire=qoi_read(std::string(s.shape)+".qoi");
    auto &input=encode?raw:wire;auto &expected=encode?wire:raw;std::vector<QB> out(expected.size()+16,0xa5);
    auto call=[&](size_t cap,QW&n){if constexpr(encode){
        using Fn=bool(*)(const QB*,size_t,QB*,size_t,QW,QW,QW*);
        return reinterpret_cast<Fn>(ptr)(input.data(),input.size(),out.data(),cap,128,12,&n);}
        else{using Fn=bool(*)(const QB*,size_t,QB*,size_t,QW*);
        return reinterpret_cast<Fn>(ptr)(input.data(),input.size(),out.data(),cap,&n);}};
    QW n=0xbeef;bench::require(!call(16,n)&&n==0xbeef&&std::all_of(out.begin(),out.end(),[](QB v){return v==0xa5;}),"short QOI destination changed state");
    bench::require(call(expected.size(),n)&&n==expected.size()&&std::equal(expected.begin(),expected.end(),out.begin())
        && std::all_of(out.begin()+n,out.end(),[](QB v){return v==0xa5;}),"QOI stock packet or source pixels differ");
    return bench::measure(s,[&](QW i){QW count;bench::require(call(expected.size(),count),"QOI refused");return count+out[(i+s.seed)%count];});
}
