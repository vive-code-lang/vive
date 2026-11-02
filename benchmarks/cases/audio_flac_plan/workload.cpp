// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <iterator>
#include <vector>
using W=std::uint64_t;using B=std::uint8_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,W,W,W,W,W,W*,W*,W*,W*);
    auto run=reinterpret_cast<Fn>(symbol);
    size_t count=std::stoul(std::string(settings.shape)),bytes=count*4,record=bytes+3*32;
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    std::vector<B> corpus{std::istreambuf_iterator<char>(file),{}};
    require(corpus.size()==record*4,"missing FLAC planner corpus");
    const std::array<W,3> modes={0,1,8};
    std::array<W,4> result;
    auto call=[&](size_t block,size_t mode,size_t extent){
        return run(corpus.data()+block*record,extent,4,modes[mode],2,count,mode==2?17:16,
                   &result[0],&result[1],&result[2],&result[3]);
    };
    for(size_t block=0;block<4;++block)for(size_t mode=0;mode<3;++mode){
        require(call(block,mode,bytes),"FLAC plan refused complete PCM");
        const auto *expected=corpus.data()+block*record+bytes+mode*32;
        for(size_t j=0;j<4;++j){
            W x=0;for(unsigned i=0;i<8;++i)x|=W(expected[j*8+i])<<(8*i);
            require(x==result[j],"FLAC order, Rice parameter or bit bounds differ");
        }
    }
    result.fill(55);
    require(!call(0,2,bytes-1)&&std::all_of(result.begin(),result.end(),[](W x){return x==55;}),"short side plane published plan");
    return measure(settings,[&](W i){const W j=i+settings.seed;call(j%4,(j/4)%3,bytes);return result[0]+result[1]+result[2]+result[3];});
}
