#include "bench.hpp"
#include <array>
namespace {
using W=std::uint64_t;
using Layout=bool(*)(W,W,W,W,W*,W*,W*);
struct Trial { W channels,samples,fmt,align,line,size,planes; };
constexpr Trial trials[]={{2,97,1,1,388,388,1},{2,1024,8,32,4096,8192,2},
                          {10,71,7,0,384,3840,10},{1,1,0,0,32,32,1},{8,65,11,64,576,4608,8}};
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto layout=reinterpret_cast<Layout>(symbol);
    for(auto t:trials) {
        W l=0,n=0,p=0;
        require(layout(t.channels,t.samples,t.fmt,t.align,&l,&n,&p) && l==t.line && n==t.size && p==t.planes,
                "sample format returned a different line, total size or plane count");
    }
    for(auto bad:std::array<std::array<W,4>,4>{{{0,1,1,0},{1,0,1,0},{1,1,12,1},{2,INT32_MAX,1,0}}}) {
        W l=UINT64_MAX,n=l,p=l;
        require(!layout(bad[0],bad[1],bad[2],bad[3],&l,&n,&p) && l==UINT64_MAX && n==l && p==l,
                "invalid sample layout wrote an output");
    }
    return measure(s,[&](W i) {
        const auto &t=trials[(i+s.seed)%std::size(trials)];W line,size,planes;
        require(layout(t.channels,t.samples,t.fmt,t.align,&line,&size,&planes),"sample layout refused");
        return (line*257+size)*257+planes;
    });
}
