// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Flip=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W,W,W*);
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    const auto flip=reinterpret_cast<Flip>(symbol);const int width=std::stoi(std::string(settings.shape))*2;
    const int height=8,pitch=width+8,cap=pitch*height;
    struct Plane{std::vector<B> src,dst;int si,di,ss,ds;};
    std::array<Plane,8> planes;
    auto call=[&](Plane &p,size_t n,W &out){
        return flip(p.src.data(),cap,p.dst.data(),n,p.si,p.ss,p.di,p.ds,width,height,&out);
    };
    for(int i=0;i<8;++i){
        auto &p=planes[i];p.ss=i&1?-pitch:pitch;p.ds=i&2?-pitch:pitch;
        p.si=p.ss<0?(height-1)*pitch:0;p.di=p.ds<0?(height-1)*pitch:0;
        p.src.assign(cap,0xa5);p.dst=p.src;auto expected=p.dst;
        for(int y=0;y<height;++y)for(int x=0;x<width;++x)
            p.src[p.si+y*p.ss+x]=3+29*i+19*y+7*x;
        for(int pair=0;pair<height/2;++pair)for(int lane=0;lane<2;++lane)
            std::copy_n(p.src.data()+p.si+(2*pair+lane)*p.ss,width,
                        expected.data()+p.di+(height-2*(pair+1)+lane)*p.ds);
        W out=0xfeed;
        require(call(p,cap,out)&&out==height&&p.dst==expected,"Bayer pair order differs");
        out=0xfeed;
        require(!call(p,width-1,out)&&out==0xfeed&&p.dst==expected,"short Bayer target changed state");
    }
    return measure(settings,[&](W i){auto &p=planes[(i+settings.seed)%planes.size()];W out;
        require(call(p,cap,out),"Bayer flip refused");return out+p.dst[p.di+i%width];});
}
