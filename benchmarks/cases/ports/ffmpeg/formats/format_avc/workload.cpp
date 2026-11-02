#include "corpus.hpp"
#include "packet_job.h"
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word,Word,Word,Word,Word,Word *,Word *);
struct AvcFrame { std::vector<Byte> packet; std::vector<FormatEvent> saves; unsigned width; Word total; };
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    const std::array<std::vector<Byte>,5> nals{{{0x41,0x22},{0x65,0x80,0x15},{6,0,0xc0},
                                               {0x67,0x42,0,0x1e,0xac},{0x68,0xce,0x31}}};
    const std::vector<std::pair<std::vector<unsigned>,Word>> scripts{
        {{1},22},{{0,1},28},{{2,1},28},{{3,4,1},0},{{0,3,4,1},6},{{4,3,4,3,1},0}
    };
    std::vector<AvcFrame> frames;
    for (unsigned width=1;width<=4;++width) for (const auto &script:scripts) {
        AvcFrame f{{},{},width,script.second};
        std::array<bool,2> seen{};
        for (auto id:script.first) {
            const auto &nal=nals[id];
            f.packet.insert(f.packet.end(),width-1,0); f.packet.push_back(Byte(nal.size()));
            if (id>=3) {
                f.saves.push_back({f.packet.size(),nal.size(),Word(!seen[id-3]),Word(nal[0]&31)});
                seen[id-3]=true;
            }
            f.packet.insert(f.packet.end(),nal.begin(),nal.end());
        }
        frames.push_back(std::move(f));
    }
    FormatJob job{}; job.fail_at=UINT64_MAX;
    Word changed=0,total=0,address=reinterpret_cast<std::uintptr_t>(&job);
    auto call=[&](const AvcFrame &f) {
        job.count=0; return kernel(f.packet.data(),f.packet.size(),f.width,address,1,9,7,&changed,&total);
    };
    for (const auto &f:frames) {
        require(call(f) && changed==!f.saves.empty() && total==f.total && job.count==f.saves.size(),
                "AVC plan differed");
        for (unsigned i=0;i<job.count;++i) {
            const auto &a=job.events[i], &b=f.saves[i];
            require(a.at==b.at && a.size==b.size && a.kind==b.kind && a.extra==b.extra,"AVC cache differed");
        }
    }
    job.fail_at=0; changed=13; total=17;
    require(!call(frames[3]) && changed==13 && total==17 && !job.count,"AVC save failure not preserved");
    job.fail_at=UINT64_MAX;
    return measure(s,[&](Word i) { const auto ok=call(frames[(i+s.seed)%frames.size()]); return total+changed+job.count+ok; });
}
