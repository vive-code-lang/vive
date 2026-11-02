#include "bench.hpp"
#include <string>
#include <vector>

namespace {
using Byte=std::uint8_t;
using Word=std::uint64_t;
using Search=bool(*)(const Byte *,std::size_t,const Byte *,std::size_t,Byte *,std::size_t,
                    Word,Word,Word,Word,Word,Word *);
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto search=reinterpret_cast<Search>(symbol);
    const bool dense=s.shape=="split-dense-one", overlap=s.shape=="split-overlap-three";
    const bool absent=s.shape.find("absent")!=s.shape.npos;
    const unsigned n=dense || overlap ? 8192 : 65536;
    const unsigned h=absent ? 7 : 3, p=absent ? 4 : 1;
    const unsigned op=s.shape.substr(0,5)=="split" ? 7 : s.shape.substr(0,5)=="rfind" ? 1 : 0;
    std::string body(n,'a'), needle=dense ? "a" : overlap ? "aba" : "01";
    std::vector<unsigned> hits;
    if (dense) {
        for (unsigned i=0;i<n;++i) hits.push_back(i);
    } else if (overlap) {
        for (unsigned i=0;i<n;++i) body[i]='a'+i%2;
        for (unsigned i=0;i+3<=n;i+=4) hits.push_back(i);
    } else {
        for (unsigned i=0;i<n;++i) body[i]='A'+(i*31+7)%23;
        if (!absent) { body.replace(n-2,2,needle);hits.push_back(n-2); }
    }
    const auto raw=std::string(h,'#')+body, pattern=std::string(p,'_')+needle+'!';
    const auto capacity=op==7 ? 16*(n+1)+16 : raw.size()+65;
    std::vector<Byte> frame(capacity,0xa5), expected=frame;
    Word digest=0;
    if (op==7) {
        std::size_t at=0;
        unsigned start=0;
        auto segment=[&](unsigned stop) {
            const Word length=stop-start;
            digest=digest*257+length+1;
            for (unsigned j=0;j<8;++j) expected[at++]=static_cast<Byte>(length>>(8*j));
            std::copy(body.begin()+start,body.begin()+stop,expected.begin()+at);
            at+=length;
        };
        for (auto hit:hits) {segment(hit);start=hit+needle.size();}
        segment(n);
    } else if (!hits.empty()) {
        digest=1+(op==1 ? hits.back() : hits.front());
    }
    Word result=~digest;
    auto call=[&]{return search(reinterpret_cast<const Byte *>(raw.data()),raw.size(),
        reinterpret_cast<const Byte *>(pattern.data()),pattern.size(),frame.data(),frame.size(),
        h,h+n,p,p+needle.size(),op,&result);};
    require(call() && result==digest && frame==expected,"incorrect typed-octet search or split frame");
    return measure(s,[&](Word i){const auto ok=call();return result+frame[i%8]+ok;});
}
