// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(B*,size_t,B*,size_t,W,W,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);bool mixed=settings.shape=="mixed";size_t bands=mixed?1:31,bytes=64*bands;
    std::array<B,2304> initial,plane,want;std::array<B,1985> scratch,expected;expected.fill(0xb4);scratch.fill(0xb4);
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(initial.data()),2304).read(reinterpret_cast<char*>(want.data()),2304)
            .read(reinterpret_cast<char*>(expected.data()),bytes)),"missing MP3 antialias granule");
    plane=initial;W count=77;
    auto call=[&](size_t n,size_t cap,W block,W mix){return run(plane.data(),n,scratch.data(),cap,block,mix,0,&count);};
    require(!call(2303,bytes,mixed?2:0,mixed)&&!call(2304,bytes-1,mixed?2:0,mixed)&&count==77,"short antialias extent admitted");
    require(call(2304,0,2,0)&&count==0&&plane==initial&&std::all_of(scratch.begin(),scratch.end(),[](B b){return b==0xb4;}),"short block altered spectra");
    require(call(2304,bytes,mixed?2:0,mixed)&&count==bands&&plane==want&&scratch==expected,"MP3 butterfly or staged spectrum differs");
    return measure(settings,[&](W i){plane=initial;call(2304,bytes,mixed?2:0,mixed);return count+plane[(i+settings.seed)%2304]+scratch[i%bytes];});
}
