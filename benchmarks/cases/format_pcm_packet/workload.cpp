#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word,Word,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto f=reinterpret_cast<Kernel>(symbol); Word size=0;
    require(f(4,16,44100,2,0,&size) && size==16384,"stereo s16 packet");
    require(f(3,24,48000,1,0,&size) && size==12288,"mono s24 packet");
    require(f(6,0,0,0,0,&size) && size==4092,"unknown rate fallback");
    require(f(4,0,0,0,960,&size) && size==8,"declared bitrate");
    size=79; require(!f(0,16,44100,2,0,&size) && size==79,"invalid alignment");
    return measure(s,[&](Word) { return f(4,16,44100,2,0,&size)+size; });
}
