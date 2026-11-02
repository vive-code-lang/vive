// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using W=std::uint64_t;using B=std::uint8_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);
    std::string shape(settings.shape);auto split=shape.find('-');
    W stage=shape.substr(0,split)=="correlation",n=std::stoul(shape.substr(split+1));
    auto read=[](const std::string &name){std::ifstream f(name,std::ios::binary);return std::vector<B>{std::istreambuf_iterator<char>(f),{}};};
    auto stereo=read(std::to_string(n)+".bin"),oracle=read(std::to_string(n)+".gold");
    require(stereo.size()>=n*4&&oracle.size()==8*n+72,"missing original FLAC texture or LPC oracle");
    std::vector<B> plane(n*4);
    for(size_t i=0;i<n;++i){
        const std::uint32_t signed_sample=std::int16_t(stereo[4*i]|(unsigned(stereo[4*i+1])<<8));
        for(unsigned k=0;k<4;++k)plane[4*i+k]=B(signed_sample>>(8*k));
    }
    const B *src=stage?oracle.data():plane.data(),*expected=oracle.data()+(stage?8*n:0);
    size_t input=stage?8*n:4*n,output=stage?72:8*n;
    std::vector<B> dst(output+1,0xa8);W count=99;
    auto call=[&](size_t bytes,size_t cap){return run(src,bytes,dst.data(),cap,n,stage,&count);};
    require(!call(input-1,output)&&!call(input,output-1)&&count==99&&std::all_of(dst.begin(),dst.end(),[](B b){return b==0xa8;}),"refused LPC window modified output");
    require(call(input,output)&&count==(stage?9:n)&&std::equal(dst.begin(),dst.begin()+output,expected)&&dst.back()==0xa8,"LPC binary64 result differs");
    return measure(settings,[&](W i){call(input,output);return count+dst[(i+settings.seed)%output];});
}
