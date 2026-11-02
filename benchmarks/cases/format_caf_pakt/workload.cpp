#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Byte *,std::size_t,Word,Word,Word,Word,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::array<Byte,8> wire{};Word used=0;
    require(f(wire.data(),8,0,4096,19,4096,&used) && used==1 && wire[0]==19,"one-byte CAF length");
    require(f(wire.data(),8,0,4096,183,4096,&used) && used==2 && wire[0]==129 && wire[1]==55,"two-byte CAF length");
    return measure(s,[&](Word i){return f(wire.data(),8,0,4096,((i+s.seed)&15)==15?183:19,4096,&used)+used+wire[0];});
}
