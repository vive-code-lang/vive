#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word,Word *,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);std::vector<Frame<4>> inputs;Word pos=64;
    for(unsigned i=0;i<64;++i){
        const Word len=(i&1)?12:0;std::vector<Byte> header{'f','r','e','e',0,0,0,0,0,0,0,Byte(len)};
        inputs.push_back({header,{0x66726565,len,len?pos+len:UINT64_MAX,0},pos});pos+=12+len;
    }
    std::vector<Byte> data{'d','a','t','a',0,0,0,0,0,0,2,92};
    inputs.push_back({data,{0x64617461,604,pos+604,600},pos});
    return parse(s,inputs,[&](const auto &v,const auto &o){return f(v.bytes.data(),12,v.arg,0,1,o[0],o[1],o[2],o[3]);});
}
