#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word,Word,Word,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto f=reinterpret_cast<Kernel>(symbol); const Word count=s.shape=="128" ? 128 : 16384;
    std::vector<Byte> entries(count*24,0xa5);
    for(Word i=0,pos=0;i<count;++i) {
        for(unsigned j=0;j<8;++j) { entries[24*i+j]=pos>>(8*j); entries[24*i+8+j]=(i*4096)>>(8*j); }
        pos+=(i&15)==15 ? 183 : 19;
    }
    struct Query {Word target,back,expected;}; std::array<Query,256> queries{};std::uint32_t rng=1;
    for(unsigned i=0;i<queries.size();++i) {
        rng=rng*1664525u+1013904223u; const Word index=rng%(count-1),back=i&1;
        queries[i]={index*4096+1,back,index+1-back};
    }
    Word result=0;
    auto seek=[&](const Query &q){return f(entries.data(),entries.size(),24,0,count,q.target,q.back,&result);};
    for(auto &q:queries) require(seek(q) && result==q.expected,"CAF seek selected the wrong packet");
    result=79; require(!f(entries.data(),entries.size(),24,0,count,~Word(0),1,&result) && result==79,"seek before first packet");
    require(f(nullptr,0,24,0,count,INT64_MAX,1,&result) && result==count-1,"CAF backward terminal seek");
    return measure(s,[&](Word i){return seek(queries[(i+s.seed)&255])+result;});
}
