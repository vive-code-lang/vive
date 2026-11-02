// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);W wide=settings.shape=="wb";
    std::array<B,576> input;std::array<B,512> expected;std::array<B,513> out;B want;
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(input.data()),input.size())
            .read(reinterpret_cast<char*>(expected.data()),expected.size()).read(reinterpret_cast<char*>(&want),1)),"missing AMR pitch history");
    out.fill(0xcd);W state=333;
    auto call=[&](size_t n,size_t cap){return run(input.data(),n,out.data(),cap,wide,&state);};
    require(!call(input.size()-1,512)&&!call(input.size(),511),"partial AMR frame accepted");
    B mode=input[0];input[0]=9;require(!call(input.size(),512),"invalid AMR speech mode accepted");input[0]=mode;
    require(state==333&&std::all_of(out.begin(),out.end(),[](B b){return b==0xcd;}),"refusal published pitch");
    require(call(input.size(),512)&&state==want&&std::equal(expected.begin(),expected.end(),out.begin())&&out.back()==0xcd,"stock lag, phase or search state differs");
    return measure(settings,[&](W i){call(input.size(),512);return state+out[(i+settings.seed)%512];});
}
