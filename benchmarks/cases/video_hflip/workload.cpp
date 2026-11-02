// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings &s){
    auto fn=reinterpret_cast<Fn>(ptr);std::string shape(s.shape);
    size_t pixels=std::stoul(shape),u=std::stoul(shape.substr(shape.find('x')+1)),n=pixels*u;
    std::array<std::vector<B>,2> src;
    std::vector<B> dst(n+2,0xa5);
    for(size_t j=0;j<src.size();++j){src[j].resize(n);std::vector<B> want(n+2,0xa5);
        for(size_t i=0;i<n;++i){B v=static_cast<B>((i*113+(i>>4)*37+j*79)^i);src[j][i]=v;want[1+(pixels-1-i/u)*u+i%u]=v;}
        W out=0xfeed;require(fn(src[j].data(),n,dst.data()+1,n,pixels,u,&out) && out==n && dst==want,"hflip pixel or guard differs");
        out=0xfeed;require(!fn(src[j].data(),n,dst.data()+1,n-1,pixels,u,&out) && out==0xfeed && dst==want,"short hflip row changed state");
    }
    return measure(s,[&](W i){auto &in=src[(i+s.seed)%2];W out;require(fn(in.data(),n,dst.data()+1,n,pixels,u,&out),"hflip refused");return out+dst[1+i%n];});
}
