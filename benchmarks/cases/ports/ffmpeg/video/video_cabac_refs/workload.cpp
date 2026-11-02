// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Plan=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W*,W*);
struct Input{std::vector<B> refs;W current,picture,longterm,family;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    auto plan=reinterpret_cast<Plan>(symbol);std::ifstream f("references.bin",std::ios::binary);
    require(bool(f),"missing stock reference lists");std::array<B,10> header;std::array<B,488> dst;std::vector<Input> inputs;
    while(f.read(reinterpret_cast<char*>(header.data()),header.size())){
        int family=header[0],n=header[1],used=header[5];
        Input input;input.family=family!=0;input.picture=header[2];input.longterm=header[3];input.current=0;
        for(int k=0;k<4;++k)input.current|=W(header[6+k])<<(8*k);
        input.refs.resize(n*(family?5:4));f.read(reinterpret_cast<char*>(input.refs.data()),input.refs.size());
        std::array<B,488> expected;expected.fill(0xa5);
        f.read(reinterpret_cast<char*>(expected.data()),used*(family?10:1));require(f.good(),"truncated stock reference list");
        if(settings.shape!=(family==0?"order":family==1?"frame":"field"))continue;
        dst.fill(0xa5);W past=0xfeed,count=0xfeed;size_t cap=family?480:32;
        require(plan(input.refs.data(),input.refs.size(),dst.data(),cap,input.current,input.picture,input.longterm,
                     input.family,&past,&count)&&past==header[4]&&count==W(used)&&dst==expected,"stock reference plan differs");
        if(n){
            past=count=0xfeed;
            require(!plan(input.refs.data(),input.refs.size(),dst.data(),0,input.current,input.picture,input.longterm,
                          input.family,&past,&count)&&past==0xfeed&&count==0xfeed&&dst==expected,"short reference plan changed state");
        }
        inputs.push_back(std::move(input));
    }
    require(inputs.size()==48,"incomplete reference-plan capture");
    return measure(settings,[&](W i){auto &p=inputs[(i+settings.seed)%inputs.size()];W past,count;
        require(plan(p.refs.data(),p.refs.size(),dst.data(),p.family?480:32,p.current,p.picture,p.longterm,p.family,
                     &past,&count),"reference plan refused");return past+count+(count?dst[0]:0);});
}
