#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word,Word,Word,Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);
    const std::array<Byte,64> first{108,186,222,254,190,190,190,190,190,190,190,54,180,212,196,220,220,4,76,108,84,52,148,218,54,116,108,84,116,92,100,124,52,116,154,22,116,108,84,92,100,60,124,116,116,140,58,30,54,116,60,124,154,126,126,222,30,254,22,148,132,92,58,30};
    std::array<Word,64> previous{};Word last=256,duration=0,next=0,flags=0;
    for(unsigned i=0;i<64;++i){previous[i]=last;const bool big=first[i]&2;const Word block=big?2048:256,prior=big?((first[i]&4)?2048:256):last;
        require(f(first[i],2,2,2,4,256,2048,last,0,&duration,&next,&flags) && duration==(block+prior)/4 && next==block && !flags,"Vorbis packet duration");
        last=block;
    }
    return measure(s,[&](Word i){auto j=(i+s.seed)&63;return f(first[j],2,2,2,4,256,2048,previous[j],0,&duration,&next,&flags)+duration+next;});
}
