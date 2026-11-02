// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <vector>
using B=uint8_t;using W=uint64_t;
struct Row{std::vector<B> input;W used,tag;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,W*,W*);auto fn=reinterpret_cast<Fn>(symbol);std::ifstream file("markers.tsv");std::vector<Row> rows;
    std::string kind;size_t n,pairs;W used,tag;uint32_t seed=711;
    while(file>>kind>>n>>used>>tag>>pairs){
        Row row{{},used,tag};row.input.resize(n);
        for(auto &v:row.input){seed=seed*1664525+1013904223;v=(seed>>24)%255;}
        for(size_t i=0;i<pairs;++i){size_t j;int v;file>>j>>v;row.input.at(j)=v;}
        if(settings.shape==kind)rows.push_back(std::move(row));
    }
    require(rows.size()>1,"missing original JPEG marker windows");
    for(auto &r:rows){used=tag=0xfeed;require(fn(r.input.data(),r.input.size(),&used,&tag)&&used==r.used&&tag==r.tag,"JPEG marker tag or cursor differs");}
    auto &r=rows.front();used=0xfeed;require(!fn(r.input.data(),r.input.size(),&used,&used)&&used==0xfeed,"overlapping JPEG cursor outputs changed");
    return measure(settings,[&](W i){auto &v=rows[(i+settings.seed)%rows.size()];require(fn(v.input.data(),v.input.size(),&used,&tag),"JPEG marker refused");return used+tag;});
}
