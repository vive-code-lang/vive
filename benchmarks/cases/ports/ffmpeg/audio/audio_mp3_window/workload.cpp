// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const float*,size_t,const float*,size_t,const float*,size_t,float*,size_t,W,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);W path=settings.shape=="scalar"?0:1;
    alignas(32) std::array<float,512> hist;alignas(32) std::array<float,32> dct;
    alignas(32) std::array<float,768> win;std::array<float,33> out;out.fill(123.0f);
    std::array<float,64> expected;std::ifstream f("slot.bin",std::ios::binary);
    require(bool(f.read(reinterpret_cast<char*>(hist.data()),sizeof(hist)).read(reinterpret_cast<char*>(dct.data()),sizeof(dct))
        .read(reinterpret_cast<char*>(win.data()),sizeof(win)).read(reinterpret_cast<char*>(expected.data()),sizeof(expected))),"missing registered MP3 synthesis slot");
    W produced=37;
    auto call=[&](size_t nh,size_t nd,size_t nw,size_t cap){return run(hist.data(),nh,dct.data(),nd,win.data(),nw,out.data(),cap,path,0xfffffffd,&produced);};
    require(!call(2047,128,3072,128)&&!call(2048,127,3072,128)&&!call(2048,128,3071,128)&&!call(2048,128,3072,127),"short synthesis view admitted");
    require(produced==37&&std::all_of(out.begin(),out.end(),[](float x){return x==123.0f;}),"refused MP3 window wrote PCM");
    require(call(2048,128,3072,128)&&produced==32&&std::memcmp(out.data(),expected.data()+32*path,128)==0&&out.back()==123.0f,"MP3 output sample bits differ");
    return measure(settings,[&](W i){call(2048,128,3072,128);std::uint32_t bits;std::memcpy(&bits,&out[(i+settings.seed)%32],4);return produced+bits;});
}
