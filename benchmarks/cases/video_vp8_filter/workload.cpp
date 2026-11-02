// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "batches.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Edge{std::array<B,8> h;std::array<B,128> before,after;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(B*,size_t,W,W,W,W,W,W,W*);auto fn=reinterpret_cast<Fn>(symbol);
    std::ifstream input("edges.bin",std::ios::binary);std::vector<Edge> edges;std::array<std::string_view,4> names{"simple","inner","outer","chroma"};
    Edge e;while(input.read(reinterpret_cast<char*>(&e),sizeof e)){
        require(e.h[0]<4,"invalid VP8 callback family");if(names[e.h[0]]==settings.shape)edges.push_back(e);
    }
    require(edges.size()==24,"missing VP8 stock edge corpus");
    auto call=[&](const Edge &r,std::array<B,128> &img,size_t n,W *written){auto &h=r.h;return fn(img.data(),n,h[0],h[1],h[3],h[4],h[5],h[6],written);};
    for(auto &r:edges){
        auto img=r.before;W count=0xfeed;require(call(r,img,8*r.h[2],&count)&&count==r.h[2]&&img==r.after,"VP8 deblock differs from original FFmpeg callback");
        img=r.before;count=0xfeed;require(!call(r,img,8*r.h[2]-1,&count)&&count==0xfeed&&img==r.before,"short VP8 edge changed state");
    }
    struct Slot{const Edge *edge;std::array<B,128> img;};std::array<Slot,64> slots;
    return video::batches(settings,64,[&](size_t j,W i){auto &s=slots[j];s.edge=&edges[i%edges.size()];s.img=s.edge->before;},
        [&](size_t j){auto &s=slots[j];W count;require(call(*s.edge,s.img,8*s.edge->h[2],&count),"VP8 deblock refused");
            return count+s.img[s.edge->h[1]?4*s.edge->h[2]:4];});
}
