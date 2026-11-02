#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);
    struct Row{Word tag,align,ch,current,expected;};
    const std::array<Row,5> rows{{{0x726d6173,0,1,0,160},{0x0200736d,256,2,0,244},{0x63626c69,50,1,0,160},{0x33706d2e,0,2,576,576},{0x324d4451,0,2,0,4096}}};
    Word result=0; auto parse=[&](Row r){return f(r.tag,r.align,r.ch,r.current,&result);};
    for(auto r:rows)require(parse(r) && result==r.expected,"CAF codec frame count");
    return measure(s,[&](Word i){return parse(rows[(i+s.seed)%rows.size()])+result;});
}
