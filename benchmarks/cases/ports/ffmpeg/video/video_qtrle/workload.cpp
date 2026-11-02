#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings&s){auto fn=reinterpret_cast<Fn>(ptr);
    constexpr size_t w=160,h=3,pitch=488;
    struct Case{std::vector<B> wire;std::array<B,h*pitch> dst;W kind;};std::array<Case,8> cases;
    for(size_t k=0;k<cases.size();++k){auto &c=cases[k];auto &p=c.wire;p.resize(4);c.dst.fill(0xa5);
        auto expected=c.dst;bool delta=s.shape=="delta", duplicate=s.shape=="duplicate";c.kind=duplicate?0:delta?1:2;
        if(!duplicate){p.insert(p.end(),{0,0});for(size_t y=0;y<h;++y){int col=delta?37:0;p.push_back(col+1);
            auto append=[&](int length,bool repeat){p.push_back(repeat?256-length:length);
                for(int x=0;x<length;++x)for(int ch=0;ch<3;++ch){B v=k*23+y*31+ch*57+(repeat?col:col+x);
                    expected[y*pitch+3*(col+x)+ch]=v;if(!repeat||x==0)p.push_back(v);}col+=length;};
            if(delta){append(8,false);append(16,true);}
            else if(s.shape=="literal"){append(80,false);append(80,false);}
            else if(s.shape=="repeat"){append(80,true);append(80,true);}
            else{append(40,false);append(80,true);append(40,false);}
            p.push_back(255);}}
        for(int i=0;i<4;++i)p[i]=p.size()>>(24-8*i);
        const auto original=c.dst;W out=0xbeef;require(!fn(p.data(),p.size()-1,c.dst.data(),c.dst.size(),w,h,pitch,0,&out)&&out==0xbeef&&c.dst==original,
                             "truncated QTRLE packet accepted");
        require(fn(p.data(),p.size(),c.dst.data(),c.dst.size(),w,h,pitch,0,&out)&&out==c.kind&&c.dst==expected,"QTRLE command or output differs");
    }
    return measure(s,[&](W i){auto &c=cases[(i+s.seed)%cases.size()];W n;require(fn(c.wire.data(),c.wire.size(),c.dst.data(),c.dst.size(),w,h,pitch,0,&n),"QTRLE refused");return n+c.dst[i%c.dst.size()];});
}
