// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <vector>
using W=std::uint64_t;
using Kernel=bool(*)(W,W,W,W*);
struct State {W count,sum,run;};
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    auto choose=reinterpret_cast<Kernel>(symbol);
    std::vector<State> states;
    for(unsigned i=0;i<256;++i) states.push_back({1+(17*i)%257,61*((37*i)%1075),i%2});
    for(unsigned bit=0;bit<31;++bit) for(int offset:{-1,0,1})
        states.push_back({17,(1u<<bit)+offset,0});
    for(auto s:states){
        W expected=0,k=0xfeed;
        while((s.count<<expected)<s.sum+s.run*(s.count/2)) ++expected;
        require(choose(s.count,s.sum,s.run,&k)&&k==expected,"Rice parameter differs");
    }
    W k=0xfeed;
    require(!choose(2,INT32_MAX,1,&k)&&k==0xfeed,"invalid run target changed parameter");
    return measure(settings,[&](W i){
        auto s=states[(i+settings.seed)%states.size()];
        require(choose(s.count,s.sum,s.run,&k),"Rice context refused");
        return k;
    });
}
