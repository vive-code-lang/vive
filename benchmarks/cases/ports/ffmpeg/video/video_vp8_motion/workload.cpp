// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Motion=bool(*)(const B*,size_t,B*,size_t,B*,size_t,W,W,W,W,W,W*);
struct Block{std::array<B,1536> src;std::array<B,336> tmp;std::array<B,256> dst;int side,x,y,linear,layout;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    static constexpr std::string_view names[]={"integer4","integer16","four-tap","six-tap","two-axis","bilinear"};
    auto fn=reinterpret_cast<Motion>(symbol);std::ifstream f("motion.bin",std::ios::binary);require(bool(f),"missing stock VP8 motion");
    std::array<B,10> h;std::vector<Block> blocks;
    auto call=[&](Block &b,size_t n,W &out){return fn(b.src.data(),1536,b.tmp.data(),b.tmp.size(),b.dst.data(),n,b.side,b.x,b.y,b.linear,b.layout,&out);};
    while(f.read(reinterpret_cast<char*>(h.data()),h.size())){
        Block b{};b.side=h[1];b.x=h[2];b.y=h[3];b.linear=h[4];b.layout=h[5];
        std::array<B,256> expected;std::array<B,336> scratch;
        f.read(reinterpret_cast<char*>(expected.data()),expected.size());f.read(reinterpret_cast<char*>(scratch.data()),scratch.size());
        require(f.good()&&h[0]<6,"truncated VP8 motion capture");if(settings.shape!=names[h[0]])continue;
        uint32_t state=uint32_t(h[6])|(uint32_t(h[7])<<8)|(uint32_t(h[8])<<16)|(uint32_t(h[9])<<24);
        for(auto &v:b.src){state^=state<<13;state^=state>>17;state^=state<<5;v=state;}
        b.tmp.fill(0xa5);b.dst.fill(0xa5);W count=0xfeed;
        require(call(b,b.side*b.side,count)&&count==W(b.side*b.side)&&b.dst==expected&&b.tmp==scratch,"stock VP8 motion or horizontal intermediate differs");
        count=0xfeed;require(!call(b,b.side*b.side-1,count)&&count==0xfeed&&b.dst==expected&&b.tmp==scratch,"short VP8 motion changed state");
        blocks.push_back(b);
    }
    require(blocks.size()==8,"incomplete VP8 motion distribution");
    return measure(settings,[&](W i){auto &b=blocks[(settings.seed+i)%8];W count;
        require(call(b,b.side*b.side,count),"VP8 motion refused");return count+b.dst[i%count];});
}
