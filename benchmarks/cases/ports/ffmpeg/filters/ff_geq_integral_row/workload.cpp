// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
#include <iterator>
#include <vector>
using Byte=std::uint8_t;
using Word=std::uint64_t;
using Bytes=std::vector<Byte>;
using Entry=bool(*)(const Byte*,size_t,const Byte*,size_t,Byte*,size_t,Word,Word);
template<class T> static T value(const Byte *p) {T v;std::memcpy(&v,p,sizeof(v));return v;}

bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    const auto entry=reinterpret_cast<Entry>(symbol);
    const std::string shape(settings.shape);
    const size_t width=shape=="gray8-wide" || shape=="gray16-wide" ? 320 : 31;
    const size_t element=shape=="gray16-wide" ? 2 : shape=="f32-small" ? 4 : 1;
    const bool top=shape=="gray8-small";
    std::ifstream file(shape+".bin",std::ios::binary);
    Bytes samples{std::istreambuf_iterator<char>(file),std::istreambuf_iterator<char>()};
    bench::require(samples.size()==4*width*element,"incomplete captured GEQ input");
    std::array<Bytes,4> previous,expected;
    Bytes output(width*8);
    std::vector<double> above(width);
    for(size_t r=0;r<4;++r) {
        if(!top) {previous[r].resize(output.size());std::memcpy(previous[r].data(),above.data(),output.size());}
        double sum=0;
        for(size_t i=0;i<width;++i) {
            const Byte *p=samples.data()+(r*width+i)*element;
            sum+=element==1 ? double(*p) : element==2 ? double(value<std::uint16_t>(p)) : double(value<float>(p));
            above[i]=sum+(top ? 0.0 : above[i]);
        }
        expected[r].resize(output.size());std::memcpy(expected[r].data(),above.data(),output.size());
        bench::require(entry(samples.data()+r*width*element,width*element,previous[r].data(),previous[r].size(),
                             output.data(),output.size(),element,0) && output==expected[r],"GEQ integral bytes differ");
    }
    const Bytes unchanged=output;
    bench::require(!entry(samples.data(),width*element-1,nullptr,0,output.data(),output.size(),element,0) &&
                   !entry(samples.data(),width*element,output.data(),1,output.data(),output.size(),element,0) &&
                   output==unchanged,"invalid GEQ row modified its output");
    bench::require(entry(nullptr,0,nullptr,0,nullptr,0,element,0),"empty GEQ row refused");
    return bench::measure(settings,[&](Word i) {
        const auto r=i%4;
        const bool ok=entry(samples.data()+r*width*element,width*element,previous[r].data(),previous[r].size(),
                            output.data(),output.size(),element,0);
        return value<Word>(output.data()+8*(width-1))+ok;
    });
}
