#include "opt_driver.hpp"
namespace bench {
using opt::Word;
static Word oracle(const std::vector<std::uint8_t>& data,Word a,Word b) { Word out=0; for(Word i=a;i<b;++i) out+=data[i]; return out; }
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(const std::uint8_t*,size_t,Word,Word,Word*)>(symbol);
    auto data=opt::bytes(136,s.seed);
    for(Word i=0;i<16;++i) {Word a=i%8,b=a+128;Word out;require(fn(data.data(),data.size(),a,b,&out) && out==oracle(data,a,b),"checked byte result");}
    Word invalid=91;require(!fn(data.data(),data.size(),2,data.size()+1,&invalid) && invalid==91,"short range published");
    return measure(s,[&](Word i){Word a=i%8,b=a+128;Word out;require(fn(data.data(),data.size(),a,b,&out),"valid view refused");return out;});
}
}
