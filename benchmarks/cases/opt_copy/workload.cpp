#include "opt_driver.hpp"
namespace bench {
using opt::Word;
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<bool (*)(const uint8_t*,size_t,uint8_t*,size_t,Word*)>(symbol);
    auto src=opt::bytes(272,s.seed);std::array<uint8_t,260> dst{};
    for (size_t i=0;i<16;++i) {
        Word out=0;dst.fill(29);require(fn(src.data()+i,256,dst.data()+2,256,&out) && out==256,"copy count");
        require(std::equal(dst.begin()+2,dst.end()-2,src.begin()+i) && dst[1]==29 && dst[258]==29,"copy bytes or canary");
    }
    Word out=91;auto original=dst;
    require(!fn(src.data(),256,dst.data(),255,&out) && out==91 && dst==original,"short map mutated destination");
    require(!fn(src.data(),256,src.data()+2,256,&out),"overlapping mutable copy");
    return measure(s,[&](Word i){Word count;require(fn(src.data()+(i%16),256,dst.data(),256,&count),"valid copy refused");return count+dst[(s.seed+i)%256];});
}
}
