#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Byte *,std::size_t,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol); const std::array<Byte,36> extra{0x00,0x00,0x00,0x24,0x61,0x6c,0x61,0x63,0x00,0x00,0x00,0x00,0x00,0x00,0x10,0x00,0x00,0x10,0x28,0x0a,0x0e,0x02,0x00,0xff,0x00,0x00,0x30,0x70,0x00,0x0d,0x43,0xe2,0x00,0x00,0xac,0x44};
    std::array<Byte,36> dst{}; Word used=0;
    auto modern=[&]{return f(extra.data()+12,24,dst.data(),36,&used);};
    require(modern() && used==36 && dst==extra,"original ALAC cookie");
    std::array<Byte,48> old{0,0,0,12,'f','r','m','a','a','l','a','c'};std::memcpy(old.data()+12,extra.data(),36);
    dst.fill(0xcc);require(f(old.data(),48,dst.data(),36,&used) && dst==extra,"legacy cookie");
    return measure(s,[&](Word i){return modern()+used+dst[(i+s.seed)%36];});
}
