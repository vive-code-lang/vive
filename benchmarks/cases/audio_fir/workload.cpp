// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const float*,size_t,const float*,size_t,float*,size_t,W,W*,W*,W*);
    auto run=reinterpret_cast<Fn>(symbol);W profile=settings.shape=="scalar"?0:5;
    alignas(64) std::array<float,168> src;alignas(64) std::array<float,96> bank;alignas(64) std::array<float,129> out;
    auto fill=[](auto &arr,int period){for(size_t i=0;i<arr.size();++i)arr[i]=float((int(i*17%period)-period/2)/(period+0.75));};
    fill(src,131);fill(bank,251);out.fill(-99);
    std::array<unsigned char,512> expected;
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(expected.data()),512)),"missing FIR output bits");
    W used=55,phase=55,frac=55;
    auto call=[&](size_t n,size_t b,size_t cap){return run(src.data(),n,bank.data(),b,out.data(),cap,profile,&used,&phase,&frac);};
    require(!call(639,sizeof(bank),512)&&!call(sizeof(src),383,512)&&!call(sizeof(src),sizeof(bank),511),"partial FIR view admitted");
    require(used==55&&phase==55&&frac==55&&std::all_of(out.begin(),out.end(),[](float x){return x==-99;}),"refusal published FIR state");
    require(call(sizeof(src),sizeof(bank),512)&&used==129&&phase==0&&frac==67,"FIR consumption clock differs");
    require(std::memcmp(out.data(),expected.data(),512)==0&&out[128]==-99,"FIR output bits differ");
    return measure(settings,[&](W i){call(sizeof(src),sizeof(bank),512);std::uint32_t bits;
        std::memcpy(&bits,&out[(i+settings.seed)%128],4);return used+phase+frac+bits;});
}
