// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstring>
#include <fstream>
using B=std::uint8_t;
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W*);
    auto convert=reinterpret_cast<Fn>(symbol);
    constexpr size_t samples=1152,src_size=samples*2,dst_size=samples*4;
    std::array<std::array<B,src_size>,4> planes;
    std::ifstream file("pcm.bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(planes.data()),sizeof planes)),"missing fixed MP3 frames");
    std::array<B,dst_size+2> dst;
    dst.fill(0xda);
    W written=73;
    auto call=[&](size_t i,size_t n,size_t cap){return convert(planes[i].data(),n,dst.data()+1,cap,samples,&written);};
    require(!call(0,src_size-1,dst_size)&&!call(0,src_size,dst_size-1)&&written==73,"short conversion accepted");
    require(std::all_of(dst.begin(),dst.end(),[](B x){return x==0xda;}),"refused conversion wrote bytes");
    for (size_t i=0;i<planes.size();++i) {
        require(call(i,src_size,dst_size)&&written==dst_size,"complete conversion refused");
        for (size_t j=0;j<samples;++j) {
            const int raw=int(planes[i][2*j])+(int(planes[i][2*j+1])<<8);
            const float expected=(raw-(raw>=32768 ? 65536:0))/32768.0f;
            require(!std::memcmp(&expected,dst.data()+1+4*j,4),"wrong normalized PCM");
        }
    }
    require(dst.front()==0xda&&dst.back()==0xda,"conversion exceeded destination");
    return measure(settings,[&](W i){call((settings.seed+i)%planes.size(),src_size,dst_size);return written+dst[1+i%dst_size];});
}
