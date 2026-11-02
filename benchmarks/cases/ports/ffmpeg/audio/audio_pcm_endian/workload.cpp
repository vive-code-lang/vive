// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);size_t unit=settings.shape=="s32be"?4:8,n=1024*unit;
    std::vector<B> src(n+1),dst(n+2,0xad),expected(n);
    for(size_t i=0;i<n;++i){const B x=B((i*37+(i/5)*13+(i>>7))&255);src[i+1]=x;expected[i-i%unit+unit-1-i%unit]=x;}
    W written=23;
    auto call=[&](size_t len,size_t cap){return run(src.data()+1,len,dst.data()+1,cap,unit,&written);};
    require(!call(n,n-1)&&!call(n-1,n)&&written==23,"partial PCM admitted");
    require(std::all_of(dst.begin(),dst.end(),[](B b){return b==0xad;}),"refusal wrote PCM");
    require(call(n,n)&&written==n&&std::equal(expected.begin(),expected.end(),dst.begin()+1),"wrong endian plane");
    require(dst.front()==0xad&&dst.back()==0xad,"PCM exceeded plane");
    return measure(settings,[&](W i){call(n,n);return written+dst[1+(i+settings.seed)%n];});
}
