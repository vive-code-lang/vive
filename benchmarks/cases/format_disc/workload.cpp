#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Byte *,std::size_t,Word,Word,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto f=reinterpret_cast<Kernel>(symbol);
    struct Record {Word tag,samples,body,layout;};
    const std::array<Record,4> cases{{{0x3140,240,960,3},{0x31c0,360,2160,3},{0x9140,240,2880,9},{0x91c0,360,6480,9}}};
    std::array<Byte,4> header{}; Word packet=0,layout=0;
    for(auto r:cases) require(f(header.data(),4,r.tag,r.samples,&packet,&layout) && packet==r.body+4 && layout==r.layout &&
        header==std::array<Byte,4>{Byte(r.body>>8),Byte(r.body),Byte(r.tag>>8),Byte(r.tag)},"Blu-ray frame header or declared size");
    packet=43; layout=44; require(!f(header.data(),4,0x2180,240,&packet,&layout) && packet==43 && layout==44,"invalid disc format published");
    return measure(s,[&](Word i){auto r=cases[(i+s.seed)&3]; return f(header.data(),4,r.tag,r.samples,&packet,&layout)+packet+layout+header[3];});
}
