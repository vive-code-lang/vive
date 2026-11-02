#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const bool padded=s.shape=="d10";
    const Word n=padded?150000:5986,payload=padded?121191:5986;
    std::vector<Byte> b(n,0);for(Word i=0;i<payload;++i)b[i]=1+i%255;
    Word result=0;require(f(b.data(),n,&result)&&result==payload,"wrong D-10 trailing extent");
    require(f(nullptr,0,&result)&&result==0,"empty chomp packet");
    return measure(s,[&](Word){return f(b.data(),n,&result)+result;});
}
