#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word *,Word *,Word *,Word *);
static void store(std::vector<Byte> &b,std::size_t at,Word value,unsigned width) {
    for (unsigned i=0;i<width;++i) { b[at+i]=Byte(value); value>>=8; }
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    std::vector<Frame<4>> frames;
    // The RF64/BW64 client covers 0, 3 and 4 PCM frames at 8, 16, 24 and 32 bits.
    for (unsigned bits : {8,16,24,32}) for (unsigned count : {0,3,4}) for (bool bw64 : {false,true}) {
        Word size=count*(bits/8), samples=bw64 ? 0 : count;
        Word body=(bits>16 ? 48 : 24)+8+size+(size&1);
        std::vector<Byte> b(28);
        store(b,0,40+body,8); store(b,8,size,8); store(b,16,samples,8);
        frames.push_back({b,{body,size,samples,0},28,1});
        frames.push_back({b,{UINT64_MAX,size,samples,0},28,0});
    }
    auto invoke=[&](const auto &f,const auto &o) {
        return kernel(f.bytes.data(),f.bytes.size(),f.arg,f.arg2,o[0],o[1],o[2],o[3]);
    };
    const auto layout=s.shape=="scattered" ? Layout::scattered : s.shape=="descending" ? Layout::descending : Layout::ascending;
    Word result[4]={11,13,17,19};
    require(!kernel(frames[0].bytes.data(),23,28,1,result,result+1,result+2,result+3) &&
            result[0]==11 && result[1]==13 && result[2]==17 && result[3]==19,"short ds64 published outputs");
    return parse(s,frames,invoke,layout);
}
