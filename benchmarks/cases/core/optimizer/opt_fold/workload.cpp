#include "opt_driver.hpp"
namespace bench {
using opt::Word;
static Word oracle(const std::vector<std::uint8_t>& data,Word a,Word b) { Word state=b,last=0,k=0;for(Word i=0;i<a;++i){last=data[i];k=((state^last)%256)*8193;state=state/256 ^ k;}return state^last^k; }
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(std::uint8_t*,size_t,Word,Word,Word*)>(symbol);
    auto data=opt::bytes(136,s.seed);
    for(Word i=0;i<16;++i) {Word a=128,b=s.seed+i;Word out;require(fn(data.data(),data.size(),a,b,&out) && out==oracle(data,a,b),"checked byte result");}
    auto shortData=data;Word invalid=91;
    Word state=7;for(auto x:shortData){Word k=((state^x)%256)*8193;state=state/256 ^ k;}
    require(!fn(shortData.data(),shortData.size(),shortData.size()+1,7,&invalid) && invalid==91 && shortData[0]==std::uint8_t(state),"short fold prefix");
    return measure(s,[&](Word i){Word a=128,b=s.seed+i;Word out;require(fn(data.data(),data.size(),a,b,&out),"valid view refused");return out;});
}
}
