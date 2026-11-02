#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Byte> pcm(16384);
    for(unsigned i=0;i<pcm.size();++i)pcm[i]=i&255;
    Word next=0,pts=0,duration=0;auto chunk=[&](Word i){return f(pcm.data(),pcm.size(),i*16384,16384,4,&next,&pts,&duration);};
    for(Word i=0;i<1024;++i)require(chunk(i)&&next==(i+1)*16384&&pts==i*4096&&duration==4096,"raw probe packet extent and clock");
    return measure(s,[&](Word i){return chunk((i+s.seed)&1023)+next+pts+duration;});
}
