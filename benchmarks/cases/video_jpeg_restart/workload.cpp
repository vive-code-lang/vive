// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Dri{std::vector<B> input;std::array<W,3> expected;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,W*,W*,W*);auto fn=reinterpret_cast<Fn>(symbol);
    // The two FATE restart files use interval 1. The other rows are the original DRI guard vectors.
    std::array<Dri,10> rows{Dri{{0,4,0,1,0xff,0xee},{4,1,1}},Dri{{0,4,0,0},{4,0,1}},
        Dri{{0,4,0xa5,0x27},{4,0xa527,1}},Dri{{0,4,255,255,'m','o','r','e'},{4,65535,1}},
        Dri{{},{0,0,0}},Dri{{0x17},{1,0,0}},Dri{{0,2},{2,0,0}},Dri{{0,4},{2,0,0}},Dri{{0,4,0xa5},{2,0,0}},Dri{{0,6,255,255},{2,0,0}}};
    std::array<W,3> out{};auto call=[&](const Dri &r){return fn(r.input.data(),r.input.size(),&out[0],&out[1],&out[2]);};
    for(auto &r:rows)require(call(r)&&out==r.expected,"JPEG DRI interval, validity or cursor differs");
    out.fill(0xfeed);require(!fn(rows[0].input.data(),6,&out[0],&out[0],&out[2])&&out[0]==0xfeed&&out[2]==0xfeed,"overlapping DRI outputs changed");
    return measure(settings,[&](W i){auto &r=rows[(i+settings.seed)%4];require(call(r),"JPEG DRI refused");return out[0]+out[1]+out[2];});
}
