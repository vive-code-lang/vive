#include "corpus.hpp"
using namespace format;
using Kernel = bool (*)(const Byte *,std::size_t,Word *);
static Word packed(Word consumed,Word removed) { return ((consumed-removed)<<32) | consumed; }
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto kernel=reinterpret_cast<Kernel>(symbol);
    std::vector<Frame<1>> boundaries{
        {{0,0,1,0x65},{0}}, {{0,0,2,9},{packed(4,0)}},
        {{0,0,3,0,0,2,9},{packed(3,1)}}, {{0,0,3,3},{packed(4,1)}},
    };
    for (const auto &b:boundaries) {
        Word result=~b.expected[0];
        require(kernel(b.bytes.data(),b.bytes.size(),&result) && result==b.expected[0],
                "incorrect start code or escape boundary");
    }
    const auto n=s.shape=="short" ? 24u : 8192u;
    std::vector<Frame<1>> frames;
    for (unsigned bank=0;bank<8;++bank) {
        std::vector<Byte> b(n);
        for (unsigned i=0;i<n;++i) b[i]=Byte(5 + (s.seed%251 + bank*17 + i*73) % 251);
        if (n==24) b[0]=0x67;
        const unsigned escaped=s.shape=="escaped" ? 40 : 0;
        for (unsigned i=0;i<escaped;++i) {
            b[4*i]=0; b[4*i+1]=0; b[4*i+2]=3; b[4*i+3]=0;
        }
        frames.push_back({std::move(b),{packed(n,escaped)}});
    }
    return parse(s,frames,[&](const auto &f,const auto &o) { return kernel(f.bytes.data(),f.bytes.size(),o[0]); });
}
