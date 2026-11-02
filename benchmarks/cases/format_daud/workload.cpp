#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Byte *,std::size_t,Word,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto f=reinterpret_cast<Kernel>(symbol);
    std::array<Byte,4> header{}; Word used=0;
    for (Word size : {0u, 7u, 36000u, 65536u, 65537u}) {
        require(f(header.data(),4,size,&used) && used==4 &&
                header==std::array<Byte,4>{Byte(size>>8),Byte(size),0x80,0x10},"incorrect DAUD prefix");
    }
    used=67; header.fill(0xcc);
    require(!f(header.data(),3,36000,&used) && used==67 &&
            header==std::array<Byte,4>{0x8c,0xa0,0xcc,0xcc},"short DAUD header effects");
    return measure(s,[&](Word) { return f(header.data(),4,36000,&used) + used + header[1]; });
}
