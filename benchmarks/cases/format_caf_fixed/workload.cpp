#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);
    struct Row{Word packets,bytes,frames;};const std::array<Row,2> rows{{{7,68,64},{2307,4,1}}};
    Word n=0,b=0,d=0;auto parse=[&](Row r){return f(0,r.bytes,r.frames,r.bytes*r.packets,2,5,&n,&b,&d);};
    for(auto r:rows)require(parse(r)&&n==r.packets&&b==r.packets*r.bytes&&d==r.frames*r.packets-7,"CAF fixed packet table");
    return measure(s,[&](Word i){return parse(rows[(i+s.seed)&1])+n+b+d;});
}
