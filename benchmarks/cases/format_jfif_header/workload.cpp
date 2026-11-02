#include "corpus.hpp"
#include "prefix.hpp"
using namespace format;
using Kernel=bool (*)(Byte *,std::size_t,const Byte *,std::size_t,const Byte *,std::size_t,
    const Byte *,std::size_t,const Byte *,std::size_t,const Byte *,std::size_t,const Byte *,std::size_t,
    const Byte *,std::size_t);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    const Byte *p=jfif_prefix.data();
    std::array<Byte,440> dst;
    auto call=[&](std::size_t size) { return kernel(dst.data(),size,p+25,16,p+54,16,p+41,12,
                                                    p+83,16,p+99,162,p+262,16,p+278,162); };
    require(call(440) && dst==jfif_prefix,"JFIF Huffman prefix differs");
    for (unsigned capacity:{0,7,8,16,23,24,52,53,81,82,260,261,439}) {
        dst.fill(0xa5);
        require(!call(capacity),"short JFIF prefix accepted");
        unsigned completed=0;
        for (unsigned end:{8,16,20,24,53,82,261}) if (end<=capacity) completed=end;
        require(std::equal(dst.begin(),dst.begin()+completed,jfif_prefix.begin()) &&
                std::all_of(dst.begin()+completed,dst.end(),[](Byte b){return b==0xa5;}),
                "short prefix changed the wrong bytes");
    }
    return measure(s,[&](Word i) { const bool ok=call(440); return dst[(i+s.seed)%440]+Word(ok); });
}
