#include "opt_driver.hpp"
namespace bench {
using opt::Word;
using Fn=bool (*)(uint8_t*,size_t,Word,Word,Word,Word*,Word*,Word*);
Sample exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<Fn>(symbol);
    std::array<uint8_t,258> data{};
    for(size_t n:{0,3,256,257}) for(Word count:{0,1,128}) {
        data.fill(57);Word ok,next,left;
        size_t completed=count ? std::min(Word(n/2),count) : n/2;
        require(fn(data.data(),n,0,count,0x6aef,&ok,&next,&left),"field loop rejected");
        require(ok==(count && completed==count) && next==2*completed && left==count-completed,"field refusal cursor");
        for(size_t i=0;i<data.size();++i) require(data[i]==(i<next ? (i%2 ? 0x6a : 0xef) : 57),"field prefix or canary");
    }
    return measure(s,[&](Word i){Word ok,next,left;require(fn(data.data(),data.size(),i&1,128,(s.seed+i)&65535,&ok,&next,&left) && ok,"valid fields refused");return next+data[21];});
}
}
