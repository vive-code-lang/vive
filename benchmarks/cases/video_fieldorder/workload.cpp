#include <array>
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "batches.hpp"
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Field=bool(*)(const B*,size_t,B*,size_t,W,W,W,W,W,W,W*);
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    const auto kernel=reinterpret_cast<Field>(symbol);
    const bool up=settings.shape.rfind("down",0)!=0,inplace=settings.shape.rfind("copy",0)!=0;
    const int width=settings.shape.find("1920")==std::string_view::npos?352:1920;
    constexpr int height=8,batch=32;
    const int pitch=width+8,cap=pitch*height;
    struct Slot{std::vector<B> original,dst;int origin,stride;};
    std::array<Slot,batch> corpus,slots;
    auto invoke=[&](Slot &s,size_t extent,W &out){
        return kernel(s.original.data(),cap,s.dst.data(),extent,s.origin,s.stride,width,height,up,inplace,&out);
    };
    for(int i=0;i<batch;++i){
        auto &s=corpus[i];s.original.assign(cap,0xa5);s.stride=i%2?pitch:-pitch;
        s.origin=s.stride>0?0:(height-1)*pitch;
        for(int y=0;y<height;++y)for(int x=0;x<width;++x)s.original[s.origin+y*s.stride+x]=3+7*x+19*(y+i);
        s.dst=s.original;auto expected=s.original;
        for(int y=0;y<height;++y){
            const int edge=inplace?1:2;
            const int from=up?(y+1<height?y+1:y-edge):(y?y-1:edge);
            std::copy_n(s.original.data()+s.origin+from*s.stride,width,expected.data()+s.origin+y*s.stride);
        }
        W out=0xfeed;
        require(invoke(s,cap,out)&&out==height&&s.dst==expected,"field-order rows differ");
        out=0xfeed;
        require(!invoke(s,width-1,out)&&out==0xfeed&&s.dst==expected,"short field-order target changed state");
        s.dst=s.original;slots[i]=s;
    }
    return video::batches(settings,batch,[&](size_t j,W i){slots[j]=corpus[i%batch];},
        [&](size_t j){W out;auto &s=slots[j];require(invoke(s,cap,out),"field order refused");return out+s.dst[s.origin];});
}
