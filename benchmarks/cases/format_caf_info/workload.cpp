#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Byte *,std::size_t,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol); const bool key=s.shape=="key";
    std::vector<Byte> src(key ? 40001 : 46001,key ? 'k' : 'v'),dst(key ? 32 : 1024,0xa5);src.back()=0;
    Word read=0,stored=0,end=0;
    auto scan=[&] {stored=0; bool ok=f(src.data(),32768,dst.data(),dst.size(),stored,&read,&stored,&end);
        return ok && f(src.data()+32768,src.size()-32768,dst.data(),dst.size(),stored,&read,&stored,&end);};
    require(scan() && read==src.size()-32768 && stored==dst.size()-1 && end==1 && dst.back()==0,"CAF metadata refill");
    for(std::size_t i=0;i+1<dst.size();++i) require(dst[i]==src.front(),"CAF metadata truncation");
    return measure(s,[&](Word){return scan()+read+stored+end+dst.front();});
}
