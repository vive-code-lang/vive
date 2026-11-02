#include "bench.hpp"
#include "views.hpp"
#include "qt_tables.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,const Byte *,std::size_t,const Byte *,std::size_t,Word,Word,Word,Word,Word *,Word *,Word *);
template<class Range> static std::vector<Byte> words(const Range &values){
    std::vector<Byte> result;for(Word v:values)for(unsigned i=0;i<4;++i)result.push_back(v>>(8*i));return result;
}
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const auto prefs=words(qt_fixture::pcm_preferences),registry=words(qt_fixture::registry);
    struct Row{std::vector<Byte> ids;Word order,mask,tag,bitmap,mode;};
    const std::array<Row,3> rows{{{words(std::array<unsigned,4>{0,1,4,5}),1,0x33,7077892,0,0},
        {words(std::array<unsigned,2>{1,0}),2,0,0,0,1},{words(std::array<unsigned,1>{0}),1,1,65536,1,0}}};
    Word tag=0,bitmap=0,mode=0;auto pick=[&](const Row &r){return f(prefs.data(),prefs.size(),registry.data(),registry.size(),r.ids.data(),r.ids.size(),r.ids.size()/4,r.order,r.mask,0,&tag,&bitmap,&mode);};
    for(auto &r:rows)require(pick(r)&&tag==r.tag&&bitmap==r.bitmap&&mode==r.mode,"MOV channel atom selection");
    return measure(s,[&](Word i){return pick(rows[(i+s.seed)%3])+tag+bitmap+mode;});
}
