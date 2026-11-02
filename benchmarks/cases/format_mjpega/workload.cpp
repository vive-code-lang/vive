#include "corpus.hpp"
using namespace format;
using Kernel = bool (*)(const Byte *,std::size_t,Word *,Word *,Word *,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    // The first packet is SAMPLE in the public FFmpeg client. Subsequent packets
    // exercise an existing APP1 directory and a truncated scan length from that suite.
    std::vector<Frame<6>> frames{
        {{0xff,0xd8,0xff,0xdb,0,7,'a','b','c','d','e',0xff,0xc4,0,4,'x','y',
          0xff,0xc0,0,3,'z',0xff,0xda,0,8,'a','b','c','d','e',0,0xff,0xd9},
         {1,48,57,63,68,76}},
        {{0xff,0xe1,0,0,0,0,0,0,'m','j','p','g'}, {2,0,0,0,0,0}},
        {{0xff,0xda,2}, {1,0,0,0,46,558}},
        {{'n','o','n','e'}, {0,0,0,0,0,0}},
    };
    if (s.shape=="original-baseline") {
        // Every 0xff before the first SOS in george-insect-rgb-baseline.jpg.
        // The planner examines marker tags, APP1 signatures and SOS length only.
        std::vector<Byte> packet(2627,0x55);
        for (const auto &m:std::array<std::pair<unsigned,Byte>,9>{{
                {0,0xd8},{2,0xee},{18,0xe2},{570,0xff},{571,0xff},{572,0xdb},
                {641,0xc0},{660,0xc4},{735,0xda}}}) {
            packet[m.first]=0xff; packet[m.first+1]=m.second;
        }
        packet[737]=0; packet[738]=12;
        frames={{std::move(packet),{1,618,706,687,781,793}}};
    }
    return parse(s,frames,[&](const auto &f,const auto &o) {
        return kernel(f.bytes.data(),f.bytes.size(),o[0],o[1],o[2],o[3],o[4],o[5]);
    });
}
