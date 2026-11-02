// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <algorithm>
#include <vector>
using B=std::uint8_t; using W=std::uint64_t;
using Predictor=bool(*)(B*,size_t,W,W,W,W,W,W*);

bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    auto predict=reinterpret_cast<Predictor>(symbol);
    int side=4, depth=8;
    std::vector<int> modes={2,4,5};
    if(settings.shape=="h264-intra16-edges"){side=16;modes={0,1};}
    else if(settings.shape=="h264-intra16-plane10"){side=16;depth=10;modes={3};}
    else require(settings.shape=="h264-intra4-dc","unknown intra predictor");
    const int unit=depth==8?1:2, pitch=64, cap=pitch*(side+2);
    struct Block { std::vector<B> plane; int origin,stride,mode; };
    std::vector<Block> blocks;
    std::uint32_t state=264;
    for(int trial=0;trial<4;++trial) for(int mode:modes) for(int sign:{1,-1}){
        const int origin=(sign>0?1:side)*pitch+2*unit, stride=sign*pitch;
        Block b{std::vector<B>(cap+8,0xa5),origin,stride,mode};
        for(int i=0;i<cap;i+=unit){
            state^=state<<13;state^=state>>17;state^=state<<5;
            int v=state&((1<<depth)-1);
            b.plane[i]=v;if(unit==2)b.plane[i+1]=v>>8;
        }
        const auto original=b.plane;
        auto edge=[&](int x,int y){int i=origin+y*stride+x*unit;return original[i]+(unit==2?256*original[i+1]:0);};
        std::vector<B> expected=original;
        int sum=0, neighbours=0;
        for(int i=0;i<side;++i){
            if(mode==2||mode==4){sum+=edge(-1,i);++neighbours;}
            if(mode==2||mode==5){sum+=edge(i,-1);++neighbours;}
        }
        int horizontal=0,vertical=0;
        if(mode==3)for(int k=0;k<16;++k){
            int weight=k-7;
            horizontal+=weight*edge(k,-1);
            vertical+=weight*edge(-1,k);
        }
        if(mode==3){horizontal-=8*edge(-1,-1);vertical-=8*edge(-1,-1);}
        for(int y=0;y<side;++y)for(int x=0;x<side;++x){
            int value=mode==0?edge(x,-1):mode==1?edge(-1,y):neighbours?(sum+neighbours/2)/neighbours:0;
            if(mode==3){
                int plane=16*(edge(15,-1)+edge(-1,15))+16;
                plane+=(x-7)*((5*horizontal+32)>>6)+(y-7)*((5*vertical+32)>>6);
                value=std::clamp(plane>>5,0,(1<<depth)-1);
            }
            int i=origin+y*stride+x*unit;
            expected[i]=value;if(unit==2)expected[i+1]=value>>8;
        }
        W written=0xfeed;
        require(predict(b.plane.data(),cap,origin,stride,depth,side,mode,&written) &&
                written==W(side*side) && b.plane==expected,"intra predictor pixels differ");
        require(!predict(b.plane.data(),side*unit-1,0,stride,depth,side,mode,&written) &&
                written==W(side*side) && b.plane==expected,"intra short plane changed state");
        blocks.push_back(std::move(b));
    }
    return measure(settings,[&](W i){
        auto &b=blocks[(i+settings.seed)%blocks.size()];W written;
        require(predict(b.plane.data(),cap,b.origin,b.stride,depth,side,b.mode,&written),"intra predictor refused");
        return written+b.plane[b.origin];
    });
}
