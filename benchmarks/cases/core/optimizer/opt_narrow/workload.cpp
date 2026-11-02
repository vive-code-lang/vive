#include "opt_driver.hpp"
namespace bench {
using opt::Word;
static Word oracle(const std::vector<std::uint8_t>& data,Word a,Word b) { Word state=a & UINT32_MAX;
    for (Word i=0;i<b;++i) { state^=data[i]; state=(state%2==0 ? state/2 : state^0xedb88320u)/256; }
    return state; }
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(const std::uint8_t*,size_t,Word,Word,Word*)>(symbol);
    auto data=opt::bytes(136,s.seed);
    for(Word i=0;i<16;++i) {Word a=s.seed+i,b=128;Word out;require(fn(data.data(),data.size(),a,b,&out) && out==oracle(data,a,b),"checked byte result");}
    Word invalid=91;require(!fn(data.data(),data.size(),0,data.size()+1,&invalid) && invalid==91,"short rolling view");
    return measure(s,[&](Word i){Word a=s.seed+i,b=128;Word out;require(fn(data.data(),data.size(),a,b,&out),"valid view refused");return out;});
}
}
