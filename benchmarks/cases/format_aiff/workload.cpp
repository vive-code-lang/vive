#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto kernel=reinterpret_cast<Kernel>(symbol);
    std::vector<Frame<3>> frames;
    for (Word samples:{4097u,262147u,2097153u}) {
        const Word extent=samples*4;
        for (Word offset=0;offset<extent;offset+=4096) {
            const Word length=std::min<Word>(4096,extent-offset);
            frames.push_back({{}, {length,offset/4,length/4},extent,offset});
        }
    }
    Word b=11,p=13,d=17;
    require(!kernel(12,3,4,&b,&p,&d) && b==11 && p==13 && d==17,"unaligned AIFF packet published words");
    return parse(s,frames,[&](const auto &f,const auto &o) { return kernel(f.arg,f.arg2,4,o[0],o[1],o[2]); });
}
