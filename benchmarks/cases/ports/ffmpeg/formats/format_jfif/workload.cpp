#include "corpus.hpp"
#include "prefix.hpp"
using namespace format;
using Kernel = bool (*)(const Byte *,std::size_t,const Byte *,std::size_t,Byte *,std::size_t,Word);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto kernel=reinterpret_cast<Kernel>(symbol);
    // The original baseline JPEG carried 2,627 input bytes and produced 3,065.
    // Source bytes following SOI are opaque to the checked writer.
    std::array<Byte,2627> packet{};
    packet[0]=0xff; packet[1]=0xd8;
    for (std::size_t i=2;i<packet.size();++i) packet[i]=Byte(i*73+s.seed);
    std::array<Byte,3065> destination{};
    require(kernel(packet.data(),packet.size(),jfif_prefix.data(),440,destination.data(),destination.size(),2),
            "JFIF packet refused");
    require(std::equal(jfif_prefix.begin(),jfif_prefix.end(),destination.begin()) &&
            std::equal(packet.begin()+2,packet.end(),destination.begin()+440),"JFIF bytes differ");
    destination.fill(0xa5);
    require(!kernel(packet.data(),packet.size(),jfif_prefix.data(),440,destination.data(),441,2) &&
            std::equal(jfif_prefix.begin(),jfif_prefix.end(),destination.begin()) && destination[440]==0xa5,
            "short destination must retain the completed prefix");
    return measure(s,[&](Word i) {
        const auto ok=kernel(packet.data(),packet.size(),jfif_prefix.data(),440,destination.data(),destination.size(),2);
        return destination[440+i%(packet.size()-2)]+Word(ok);
    });
}
