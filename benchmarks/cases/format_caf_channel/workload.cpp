#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word,Word *,Word *,Word *,Word *,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Frame<7>> frames;
    struct Row{unsigned tag,mask,rows,ch,mode;};
    for(Row r:std::array<Row,4>{{{108u<<16|4,0,0,4,3},{0x10000,1,0,1,2},{0,0,2,2,1},{0x10000,0x60f,0,6,2}}}){
        std::vector<Byte> b(12+r.rows*20);auto put=[&](unsigned at,unsigned n){for(unsigned i=0;i<4;++i)b[at+i]=n>>(24-8*i);};
        put(0,r.tag);put(4,r.mask);put(8,r.rows);if(r.rows){put(12,2);put(32,1);}
        frames.push_back({b,{r.mode,r.tag,r.mask,r.rows,r.rows,r.ch,0},r.ch});
    }
    return parse(s,frames,[&](const auto &r,const auto &o){return f(r.bytes.data(),r.bytes.size(),r.bytes.size(),r.arg,1,o[0],o[1],o[2],o[3],o[4],o[5],o[6]);});
}
