// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <algorithm>
#include <array>
using B=std::uint8_t;using W=std::uint64_t;
using Swap=bool(*)(B*,size_t,W,W*);
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    auto swap=reinterpret_cast<Swap>(symbol);
    const size_t width=std::stoul(std::string(settings.shape));
    constexpr size_t cap=8192;
    alignas(64) std::array<std::array<B,cap>,8> buffers;
    for(size_t row=0;row<buffers.size();++row){
        auto &buf=buffers[row];
        for(size_t i=0;i<cap;++i)buf[i]=(i+row)*31+(i+row)/3;
        const auto original=buf;auto expected=original;
        std::copy_n(original.begin()+width,width,expected.begin());
        std::copy_n(original.begin(),width,expected.begin()+width);
        W out=0xfeed;
        require(swap(buf.data(),cap,width,&out)&&out==width&&buf==expected,"swapped byte windows differ");
        require(swap(buf.data(),cap,width,&out)&&buf==original,"second swap changed backing");
        out=0xfeed;
        require(!swap(buf.data(),2*width-1,width,&out)&&out==0xfeed&&buf==original,"short swap changed backing");
    }
    return measure(settings,[&](W i){
        auto &buf=buffers[(i+settings.seed)%buffers.size()];W out;
        require(swap(buf.data(),cap,width,&out),"window swap refused");
        return out+buf[i%width];
    });
}
