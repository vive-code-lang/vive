#include "corpus.hpp"
using namespace format;
using Kernel = bool (*)(const Byte *,std::size_t,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    std::vector<Frame<3>> windows{{{}, {0,0,0}}, {{255},{1,255,0}},
        {{3,1,2,3,0,0x3b},{5,0,1}}, {{2,7,8,4,9,10},{4,4,0}}};
    std::vector<Byte> full(4096);
    for (std::size_t i=0;i<full.size();i+=256) full[i]=255;
    windows.push_back({full,{4096,0,0}});
    full.back()=0; full.push_back(0); windows.push_back({std::move(full),{4097,0,1}});
    return parse(s,windows,[&](const auto &f,const auto &o) {
        return kernel(f.bytes.data(),f.bytes.size(),o[0],o[1],o[2]);
    });
}
