// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Parameters{std::array<W,8> args;std::array<B,48> result;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(B*,size_t,W,W,W,W,W,W,W,W,W*);auto fn=reinterpret_cast<Fn>(symbol);std::ifstream in("parameters.tsv");std::vector<Parameters> rows;
    Parameters r;while(in>>r.args[0]){
        for(size_t i=1;i<8;++i)in>>r.args[i];r.result.fill(0xa5);
        for(unsigned i=0;i<11;++i){W v;in>>v;for(int b=0;b<4;++b)r.result[i*4+b]=v>>(8*b);}
        require(bool(in),"incomplete original JLSState");
        if((settings.shape=="defaults")==bool(r.args[2]))rows.push_back(r);
    }
    require(rows.size()==180,"missing original JPEG-LS parameter states");std::array<B,48> dst;
    auto call=[&](const Parameters &r,size_t n,W *count){auto &a=r.args;return fn(dst.data(),n,a[0],a[1],a[2],a[3],a[4],a[5],a[6],a[7],count);};
    for(auto &r:rows){dst.fill(0xa5);W n=0xfeed;require(call(r,44,&n)&&n==44&&dst==r.result,"original JLSState parameters differ");
        dst.fill(0xa5);auto old=dst;n=0xfeed;require(!call(r,43,&n)&&dst==old&&n==0xfeed,"short JPEG-LS parameter state changed");}
    return measure(settings,[&](W i){auto &r=rows[(i+settings.seed)%rows.size()];W n;require(call(r,44,&n),"JPEG-LS parameters refused");return n+dst[40];});
}
