#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Kernel = bool (*)(const Byte *,std::size_t,const Byte *,std::size_t,Byte *,std::size_t,Word *);
struct History { std::string_view shape; unsigned order,n,q; };
constexpr History cases[]={{"empty",0,0,4},{"ascending-16",0,16,32},{"ascending-256",0,256,256},
    {"reverse-256",1,256,256},{"permuted-256",2,256,256},{"repeated-1024",2,1024,512},
    {"eight-keys-4096",3,4096,512}};
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    const auto row=std::find_if(std::begin(cases),std::end(cases),[&](const History &x){return x.shape==s.shape;});
    require(row!=std::end(cases),"unknown octet collection history");
    std::vector<Byte> keys(row->n+1),queries(row->q),expected;
    std::array<Word,256> first;
    first.fill(UINT64_MAX);
    auto word=[&](Word v){for (unsigned j=0;j<8;++j) expected.push_back(static_cast<Byte>(v>>(8*j)));};
    for (unsigned i=0;i<row->n;++i) {
        const auto key=static_cast<Byte>(row->order==0 ? i : row->order==1 ? 255-i :
                                         row->order==2 ? 37*i+19 : (37*i+19)&7);
        keys[i]=key;
        bool fresh=first[key]==UINT64_MAX;
        expected.push_back(fresh);expected.push_back(fresh);
        if (fresh) first[key]=i;
    }
    for (unsigned i=0;i<row->q;++i) {
        queries[i]=static_cast<Byte>(53*i+11);
        word(first[queries[i]]);word(first[queries[i]]);
    }
    for (unsigned key=0;key<256;++key) if (first[key]!=UINT64_MAX) {
        expected.push_back(static_cast<Byte>(key));word(first[key]);
    }
    const auto count=expected.size();
    const auto capacity=2*row->n+16*row->q+9*std::min(row->n,256u);
    expected.insert(expected.begin(),0xa5);expected.resize(capacity+2,0xa5);
    std::vector<Byte> frame(expected.size(),0xa5);
    Word written=UINT64_MAX;
    auto call=[&]{return kernel(keys.data(),row->n,queries.data(),row->q,frame.data()+1,capacity,&written);};
    require(call() && written==count && frame==expected,"incorrect octet insertion, query or sorted removal history");
    return measure(s,[&](Word i){const bool ok=call();return written+frame[1+i%count]+ok;});
}
