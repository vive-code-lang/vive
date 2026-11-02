// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
using B=std::uint8_t;
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    using Fn=bool(*)(const B*,size_t,B*,size_t,W*);
    auto dct=reinterpret_cast<Fn>(symbol);
    std::array<std::array<B,256>,4> bands;
    std::ifstream file("bands.bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(bands.data()),sizeof bands)),"missing stock DCT bands");
    std::array<B,130> output;
    output.fill(0xcd);
    W written=53;
    auto call=[&](size_t ix,size_t n,size_t cap){return dct(bands[ix].data(),n,output.data()+1,cap,&written);};
    require(!call(0,127,128)&&!call(0,128,127)&&written==53,"short DCT band accepted");
    require(std::all_of(output.begin(),output.end(),[](B x){return x==0xcd;}),"refused DCT stored");
    for (size_t i=0;i<bands.size();++i) {
        require(call(i,128,128)&&written==32,"complete DCT refused");
        require(std::equal(output.begin()+1,output.end()-1,bands[i].begin()+128),"wrong DCT bits");
    }
    require(output.front()==0xcd&&output.back()==0xcd,"DCT exceeded output");
    return measure(settings,[&](W i){call((i+settings.seed)%bands.size(),128,128);return written+output[1+(i%128)];});
}
