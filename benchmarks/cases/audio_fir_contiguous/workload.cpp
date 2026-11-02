// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,const B*,size_t,const B*,size_t,B*,size_t,W*);auto run=reinterpret_cast<Fn>(symbol);
    std::ifstream f("callback.bin",std::ios::binary);std::vector<B> trace{std::istreambuf_iterator<char>(f),{}};
    auto u32=[](const B *p){return unsigned(p[0])|(unsigned(p[1])<<8)|(unsigned(p[2])<<16)|(unsigned(p[3])<<24);};
    require(trace.size()>=16,"missing FFmpeg resampler callback");
    const size_t n=4*u32(trace.data()),b=4*u32(trace.data()+4);
    require(u32(trace.data()+8)==32&&u32(trace.data()+12)==441&&trace.size()==16+n+b+1024+512,"incorrect recorded FIR geometry");
    const B *src=trace.data()+16,*bank=src+n,*schedule=bank+b,*expected=schedule+1024;
    std::array<B,513> out;out.fill(0xb6);W count=55;
    auto call=[&](size_t sn,size_t bn,size_t slots,size_t cap){return run(src,sn,bank,bn,schedule,slots,out.data(),cap,&count);};
    require(!call(n,b,1023,512)&&!call(n,b,1024,511)&&!call(n,127,1024,512)&&count==55
            &&std::all_of(out.begin(),out.end(),[](B x){return x==0xb6;}),"invalid FIR geometry published a sample");
    size_t prefix=0;while(prefix<128&&u32(schedule+8*prefix)+128<=n-4)++prefix;
    require(prefix>0&&prefix<128&&!call(n-4,b,1024,512)&&count==55,"truncated FIR window admitted");
    require(std::equal(out.begin(),out.begin()+4*prefix,expected)&&std::all_of(out.begin()+4*prefix,out.end(),[](B x){return x==0xb6;}),"wrong partial FIR output");
    require(call(n,b,1024,512)&&count==128&&std::equal(out.begin(),out.begin()+512,expected)&&out.back()==0xb6,"FMA3 row output bits differ");
    return measure(settings,[&](W i){call(n,b,1024,512);return count+out[(i+settings.seed)%512];});
}
