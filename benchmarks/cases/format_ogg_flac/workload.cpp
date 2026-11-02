#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Frame<3>> corpus;
    struct Row{unsigned size;std::array<Byte,5> prefix;Word action;};
    const Row first{1255,{0xff,0xf8,0x59,0x08,0},0},second{1163,{0xff,0xf8,0x79,0x08,1},0};
    for(auto r:std::array<Row,6>{first,second,Row{51,{127,'F','L','A','C'},1},Row{77,{132,0,0,73,12},2},first,second}){
        std::vector<Byte> bytes(r.size,0x55);std::copy(r.prefix.begin(),r.prefix.end(),bytes.begin());
        corpus.push_back({bytes,{r.action,r.action==2 ? 4u:0u,r.action==2 ? r.size-4:0u}});
    }
    return parse(s,corpus,[&](const auto &r,const auto &o){return f(r.bytes.data(),r.bytes.size(),o[0],o[1],o[2]);});
}
