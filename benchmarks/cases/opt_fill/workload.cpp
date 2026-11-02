#include "opt_driver.hpp"
namespace bench {
using opt::Word;
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(uint8_t*,size_t,Word,Word,Word*)>(symbol);
    std::array<uint8_t,257> dst{};Word out;
    for(Word at:{0,1,256,257}) {
        dst.fill(0x6b);require(fn(dst.data(),dst.size(),at,0xad07,&out) && out==((257-at)/2)*2,"field count");
        for(size_t i=0;i<dst.size();++i) require(dst[i]==(i<at || i>=at+out ? 0x6b : ((i-at)%2 ? 7 : 0xad)),"field bytes");
    }
    out=91;const auto original=dst;
    require(!fn(dst.data(),dst.size(),1,65536,&out) && out==91 && dst==original,"field value refusal");
    return measure(s,[&](Word i){Word val=(s.seed+i)&65535;require(fn(dst.data(),dst.size(),i&1,val,&out),"fill refused");return out+dst[19];});
}
}
