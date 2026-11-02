// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W*,W*,W*);auto run=reinterpret_cast<Fn>(symbol);
    W mode=std::stoul(std::string(settings.shape)),channels=mode?6:2,bits=mode?24:16,phase=2;
    std::ifstream f(mode?"surround.bin":"stereo.bin",std::ios::binary);
    std::vector<B> trace{std::istreambuf_iterator<char>(f),{}};
    const size_t native=197*channels*(mode?4:2),wire=4+197*channels/2*(1+bits/4);
    require(trace.size()==2*native+wire,"missing registered S302M packet");
    bool pack=mode!=2;size_t n=pack?native:wire-4,cap=pack?wire:native;
    const B *src=pack?trace.data():trace.data()+native+4,*expected=trace.data()+native+(pack?0:wire);
    std::vector<B> dst(cap+1,0xac);W wrote=99,next=99,kind=99;
    auto call=[&](size_t bytes,size_t room,W ph){return run(src,bytes,dst.data(),room,mode,ph,&wrote,&next,&kind);};
    require(!call(n-1,cap,phase)&&!call(n,cap-1,phase),"short AES3 view admitted");
    if(pack)require(!call(n,cap,192),"invalid AES3 phase admitted");
    require(wrote==99&&next==99&&kind==99&&std::all_of(dst.begin(),dst.end(),[](B x){return x==0xac;}),"refusal published AES3 state");
    require(call(n,cap,phase)&&wrote==cap&&next==(pack?7:0)&&kind==(pack?0:32)&&std::equal(dst.begin(),dst.begin()+cap,expected)&&dst.back()==0xac,"stock AES3 wire, PCM or phase differs");
    return measure(settings,[&](W i){call(n,cap,phase);return wrote+next+kind+dst[(i+settings.seed)%cap];});
}
