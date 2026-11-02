#include "bench.hpp"
#include <vector>
#include <array>
using B=std::uint8_t;using W=std::uint64_t;using Fn=bool(*)(const B*,size_t,W,W,W*);
bench::Sample bench::exercise(void *ptr,const Settings&s){auto fn=reinterpret_cast<Fn>(ptr);
    std::array<std::vector<B>,3> nal{std::vector<B>(24,5),std::vector<B>(8192,5),std::vector<B>(8152,5)};
    const W expected[]={189,65530,65148};
    nal[0].back()=4;nal[1].back()=32;nal[2][8143]=8;std::fill(nal[2].begin()+8144,nal[2].end(),0);
    for(size_t k=0;k<3;++k){W count=42;require(fn(nal[k].data(),nal[k].size(),1,1,&count)&&count==expected[k],"RBSP bit count");}
    W out=42;require(!fn(nal[0].data(),24,25,1,&out)&&out==42,"oversized header accepted");
    return measure(s,[&](W i){auto &v=nal[(i+s.seed)%3];W n;require(fn(v.data(),v.size(),1,1,&n),"RBSP bits refused");return n;});}
