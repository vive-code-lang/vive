// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W*);auto run=reinterpret_cast<Fn>(symbol);
    std::string s(settings.shape);bool encode=s.back()=='e';s.resize(s.size()-2);
    std::ifstream f(s+".bin",std::ios::binary);std::vector<B> corpus{std::istreambuf_iterator<char>(f),{}};
    W bd=s.front()=='b',bits=s.find("24")!=std::string::npos?24:16,channels=s.find("surround")!=std::string::npos?6:2;
    size_t samples=256*channels,native=samples*(bits==16?2:4),wire=samples*(bits/8);
    require(corpus.size()==2*native+wire,"missing disc PCM history");
    const B *src=encode?corpus.data():corpus.data()+native,*expected=encode?corpus.data()+native:corpus.data()+native+wire;
    size_t in=encode?native:wire,out=encode?wire:native;
    std::vector<B> dst(out+2,0xa5);W wrote=95;
    auto call=[&](size_t n,size_t cap){return run(src,n,dst.data()+1,cap,bd,encode,bits,channels,&wrote);};
    require(!call(in-1,out)&&!call(in,out-1)&&wrote==95&&std::all_of(dst.begin(),dst.end(),[](B x){return x==0xa5;}),"invalid disc PCM plane wrote data");
    require(call(in,out)&&wrote==out&&std::equal(dst.begin()+1,dst.begin()+1+out,expected)&&dst.front()==0xa5&&dst.back()==0xa5,"disc PCM payload or channel order differs");
    return measure(settings,[&](W i){call(in,out);return wrote+dst[1+(i+settings.seed)%out];});
}
