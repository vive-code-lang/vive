#include "opt_driver.hpp"
#include <cstring>
namespace bench {
using opt::Word;
using Fn=bool (*)(const uint8_t*,size_t,const uint8_t*,size_t,uint8_t*,size_t,Word,Word,Word,Word,Word*);
Sample exercise(void *symbol,const Settings &settings) {
    auto fn=reinterpret_cast<Fn>(symbol);
    std::array<float,64> x,y;
    Word seed=settings.seed|1;
    for (unsigned group=0;group<8;group+=2) for(unsigned k=0;k<8;++k) {
        auto i=group*8+k;
        x[i]=float(1+opt::next(seed)%16)/4; y[i]=float(1+opt::next(seed)%8)/4;
        x[i+8]=-x[i];y[i+8]=y[i];
    }
    auto xp=reinterpret_cast<const uint8_t*>(x.data()),yp=reinterpret_cast<const uint8_t*>(y.data());
    std::array<uint8_t,56> state{};
    const std::array<unsigned,8> lanes={2,0,3,5,1,4,7,6};
    Word done,metadata[3];
    require(fn(xp,256,yp,32,state.data(),56,1,0,0,3,&done) && done==1,"short fused row");
    for(unsigned k=0;k<8;++k) {float v;std::memcpy(&v,state.data()+4*lanes[k],4);require(v==x[k]*y[k],"lane permutation");}
    std::memcpy(metadata,state.data()+32,24);
    require(metadata[0]==32 && metadata[1]==32 && metadata[2]==2,"short-row cursor state");
    done=91;require(!fn(xp,256,yp,256,state.data(),31,1,0,0,8,&done) && done==91,"short accumulator published");
    state.fill(0);
    require(fn(xp,256,yp,256,state.data(),56,2,0,0,8,&done) && done==2,"complete fused row");
    require(std::all_of(state.begin(),state.begin()+32,[](auto b){return b==0;}),"paired finite products must cancel");
    std::memcpy(metadata,state.data()+32,24);require(metadata[0]==256 && metadata[1]==256 && metadata[2]==0,"finished cursors");
    return measure(settings,[&](Word i){Word out;require(fn(xp,256,yp,256,state.data(),56,2,0,0,8,&out),"finite row refused");return out+state[i%32];});
}
}
