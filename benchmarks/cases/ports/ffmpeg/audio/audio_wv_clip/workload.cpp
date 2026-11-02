// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <iterator>
#include <vector>
using W=std::uint64_t;using B=std::uint8_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W);
    auto run=reinterpret_cast<Fn>(symbol);
    std::ifstream trace("hybrid.bin",std::ios::binary),stock("s32le.bin",std::ios::binary);
    std::vector<B> capture{std::istreambuf_iterator<char>(trace),{}}, expected{std::istreambuf_iterator<char>(stock),{}};
    constexpr size_t count=256,len=count*4,offset=24+5*80+len;
    require(capture.size()==24+2*5*80+2*len&&expected.size()==len,"missing 24-bit hybrid WavPack block");
    std::vector<B> out(len+8,0xbd);
    auto call=[&](const B *src,size_t n,size_t cap,W declared,W post){
        return run(src,n,out.data(),cap,8,0xff800000,0x7fffff,declared,post);
    };
    require(!call(capture.data()+offset,len-1,len,0,8)&&!call(capture.data()+offset,len,len-1,0,8)
            &&std::all_of(out.begin(),out.end(),[](B x){return x==0xbd;}),"refused geometry modified output");
    // A 4-bit declared shift reduces the clip limits before the final 12-bit alignment.
    const std::array<B,16> edges={0,0,0,128, 255,255,255,127, 255,255,255,255, 1,0,0,0};
    const std::array<B,16> clamped={0,0,0,128, 0,240,255,127, 0,240,255,255, 0,16,0,0};
    require(call(edges.data(),edges.size(),edges.size(),4,12)&&std::equal(clamped.begin(),clamped.end(),out.begin()),"declared shift or signed clipping mismatch");
    require(call(capture.data()+offset,len,len,0,8)&&std::equal(expected.begin(),expected.end(),out.begin()),"stock hybrid PCM mismatch");
    require(std::all_of(out.begin()+len,out.end(),[](B x){return x==0xbd;}),"clip output overrun");
    return measure(settings,[&](W i){call(capture.data()+offset,len,len,0,8);return out[(i+settings.seed)%len];});
}
