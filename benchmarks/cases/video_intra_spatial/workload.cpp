// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Predict=bool(*)(B*,size_t,W,W,W,W,W,W,W,W*);
struct Block{std::array<B,640> plane;int origin,stride,lo,extent;B kind,mode,h,depth;W right;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    auto predict=reinterpret_cast<Predict>(symbol);
    std::ifstream file("h264-intra.bin",std::ios::binary);require(bool(file),"missing stock prediction capture");
    std::vector<Block> blocks;std::array<B,9> h;
    auto call=[&](Block &b,int n,W &count){return predict(b.plane.data()+b.lo,n,b.origin-b.lo,b.stride,b.depth,b.h,b.mode,b.right,b.kind,&count);};
    while(file.read(reinterpret_cast<char*>(h.data()),h.size())){
        Block b{};b.kind=h[0];b.mode=h[1];b.h=h[2];b.depth=h[3];b.stride=h[4]?-32:32;
        b.origin=32*(h[4]?b.h:1)+8;
        for(int i=0;i<4;++i)b.right|=W(h[5+i])<<(8*i);
        file.read(reinterpret_cast<char*>(b.plane.data()),b.plane.size());auto expected=b.plane;
        int cols=b.kind?8:4,unit=b.depth>8?2:1,width=cols*unit;
        int lo=b.origin,hi=b.origin+width;
        for(int y=0;y<b.h;++y){
            int start=b.origin+y*b.stride;
            file.read(reinterpret_cast<char*>(expected.data()+start),width);
            bool left=b.kind||b.mode==12||(b.mode>=8&&b.mode<=10);
            lo=std::min(lo,start-(left?unit:0));hi=std::max(hi,start+width);
        }
        if(b.kind||b.mode!=12){int t=b.origin-b.stride;bool corner=b.kind||(b.mode>=8&&b.mode<=10);
            lo=std::min(lo,t-(corner?unit:0));hi=std::max(hi,t+width);}
        b.lo=lo;b.extent=hi-lo;require(file.good(),"truncated stock prediction capture");
        if(settings.shape!=(b.kind?(b.h==8?"420":"422"):"directions"))continue;
        W count=0xfeed;
        require(call(b,b.extent,count)&&count==W(cols*b.h)&&b.plane==expected,"stock intra prediction differs");
        count=0xfeed;
        require(!call(b,width-1,count)&&count==0xfeed&&b.plane==expected,"short intra plane changed state");
        blocks.push_back(b);
    }
    require(blocks.size()==(settings.shape=="directions"?48:16),"incomplete stock predictor distribution");
    return measure(settings,[&](W i){auto &b=blocks[(i+settings.seed)%blocks.size()];W count;
        require(call(b,b.extent,count),"stock predictor shape refused");return count+b.plane[b.origin];});
}
