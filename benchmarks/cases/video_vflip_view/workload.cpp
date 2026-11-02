// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <vector>
using W=std::uint64_t;using Flip=bool(*)(W,W,W,W,W,W,W,W*,W*);
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    auto flip=reinterpret_cast<Flip>(symbol);
    struct Plane{W index,height,sub,origin,stride,low,high,expected;};std::vector<Plane> planes;
    for(int height:{288,1080})for(int index:{0,1,2})for(int sign:{-1,1}){
        W width=height==288?352:1920,sub=index?1:0,rows=(height+(1<<sub)-1)>>sub;
        W pitch=width>>sub,low=0x100000,high=low+rows*pitch-1,last=low+(rows-1)*pitch;
        planes.push_back({W(index),W(height),sub,sign>0?low:last,sign>0?pitch:0-pitch,low,high,sign>0?last:low});
    }
    for(auto p:planes){
        W address=0xfeed,step=0xfeed;
        require(flip(p.index,p.height,p.sub,p.origin,p.stride,p.low,p.high,&address,&step)&&
                address==p.expected&&step==0-p.stride,"vertical view descriptor differs");
        address=step=0xfeed;
        require(!flip(p.index,p.height,p.sub,p.origin,p.stride,p.origin,p.origin,&address,&step)&&
                address==0xfeed&&step==0xfeed,"short vertical view changed descriptor");
    }
    return measure(settings,[&](W i){auto p=planes[(settings.seed+i)%planes.size()];W address,step;
        require(flip(p.index,p.height,p.sub,p.origin,p.stride,p.low,p.high,&address,&step),"vertical view refused");
        return address+step;});
}
