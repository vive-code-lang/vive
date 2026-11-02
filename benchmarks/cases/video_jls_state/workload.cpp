// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Kernel=bool(*)(B*,size_t,B*,size_t,B*,size_t,B*,size_t,B*,size_t,W,W);
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    auto reset=reinterpret_cast<Kernel>(symbol);
    constexpr std::array<size_t,5> lengths={4*367,4*367,4*365,4*367,4*4};
    std::array<std::vector<B>,5> arrays;
    for(size_t j=0;j<arrays.size();++j) arrays[j].resize(lengths[j]+8,0xa5);
    auto call=[&](W big,W seed,size_t count_size){
        return reset(arrays[0].data(),lengths[0],arrays[1].data(),lengths[1],arrays[2].data(),lengths[2],
                     arrays[3].data(),count_size,arrays[4].data(),lengths[4],big,seed);
    };
    for(W seed:{2,4,16,1024})for(W big:{0,1}){
        for(auto &a:arrays)std::fill(a.begin(),a.end(),0xa5);
        require(call(big,seed,lengths[3]),"context reset refused");
        for(size_t j=0;j<arrays.size();++j)for(size_t i=0;i<arrays[j].size();++i){
            W v=j==0?seed:j==3?1:0;
            B expected=i>=lengths[j]?0xa5:v>>(8*(big?3-i%4:i%4));
            require(arrays[j][i]==expected,"context arrays differ");
        }
    }
    for(auto &a:arrays)std::fill(a.begin(),a.end(),0xa5);
    require(!call(0,4,7),"partial context word accepted");
    for(size_t j=0;j<arrays.size();++j)for(size_t i=0;i<arrays[j].size();++i){
        B expected=0xa5;
        if(j==0&&i<lengths[0])expected=i%4?0:4;
        if(j==3&&i<4)expected=i?0:1;
        require(arrays[j][i]==expected,"partial reset wrote outside completed entries");
    }
    return measure(settings,[&](W i){
        W seed=2+(i+settings.seed)%1024;
        require(call(0,seed,lengths[3]),"context reset refused");
        return W(arrays[0][i%lengths[0]])+arrays[3][0];
    });
}
