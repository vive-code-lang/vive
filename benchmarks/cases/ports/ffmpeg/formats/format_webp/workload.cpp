#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word *,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    const std::vector<std::pair<std::array<Byte,4>,std::vector<Byte>>> chunks{
        {{'V','P','8','X'},{60,0,0,0,1,0,0,1,0,0}},{{'I','C','C','P'},{'p','r','o','f','i','l','e'}},
        {{'J','U','N','K'},{'o','d','d'}},{{'j','U','n','K'},{}},
        {{'E','X','I','F'},{'m','e','t','a','d','a','t','a'}},{{'X','M','P',' '},{'x'}}
    };
    std::vector<Byte> stream{'R','I','F','F',0,0,0,0,'W','E','B','P'};
    std::vector<Frame<4>> frames;
    for (const auto &c:chunks) {
        const Word pos=stream.size(),n=c.second.size();
        stream.insert(stream.end(),c.first.begin(),c.first.end());
        stream.insert(stream.end(),{Byte(n),0,0,0});
        stream.insert(stream.end(),c.second.begin(),c.second.end()); if (n&1) stream.push_back(0);
        Word tag=0; for (Byte b:c.first) tag=(tag<<8)|b;
        frames.push_back({{}, {tag,n,pos+8,stream.size()},pos});
    }
    stream[4]=Byte(stream.size()-8);
    for (auto &f:frames) f.bytes=stream;
    const auto layout=s.shape=="scattered" ? Layout::scattered : s.shape=="descending" ? Layout::descending : Layout::ascending;
    Word out[4]={11,13,17,19};
    stream.back()=3;
    require(!kernel(stream.data(),stream.size(),frames.back().arg,out,out+1,out+2,out+3) &&
            out[0]==11 && out[1]==13 && out[2]==17 && out[3]==19,"nonzero RIFF pad published outputs");
    return parse(s,frames,[&](const auto &f,const auto &o) {
        return kernel(f.bytes.data(),f.bytes.size(),f.arg,o[0],o[1],o[2],o[3]);
    },layout);
}
