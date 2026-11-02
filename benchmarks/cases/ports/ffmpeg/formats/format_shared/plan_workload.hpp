#pragma once
#include "corpus.hpp"
#include "packet_job.h"
namespace format {
using PlanKernel = bool (*)(const Byte *,std::size_t,Word,Word,Word,Word *);
struct PlanFrame { std::vector<Byte> bytes; std::vector<FormatEvent> expected; Word width; };
inline PlanFrame plan_frame(bool vvc,Word width,Word extra,const std::vector<unsigned> &kinds,int insertion) {
    PlanFrame frame{{},{},width};
    for (std::size_t i=0;i<kinds.size();++i) {
        frame.bytes.insert(frame.bytes.end(),width-1,0);
        frame.bytes.push_back(3);
        const Word body=frame.bytes.size(), prefix=int(i)==insertion ? extra : 0;
        const auto type=kinds[i];
        frame.bytes.insert(frame.bytes.end(),{Byte(vvc ? 0 : type<<1),Byte(vvc ? (type<<3)|1 : 1),Byte(i)});
        frame.expected.push_back({body,3,prefix,0});
    }
    return frame;
}
inline bench::Sample check_plan(void *symbol,const bench::Settings &s,bool vvc) {
    const auto kernel=reinterpret_cast<PlanKernel>(symbol);
    const Word extra=vvc ? 69 : 53; // Registered clients prepend their full cached configuration.
    std::vector<std::pair<std::vector<unsigned>,int>> lists=vvc
        ? std::vector<std::pair<std::vector<unsigned>,int>>{{{7},0},{{20,20,19,7},2},{{19,8,20,9},0},{{14,15,16,19,20},-1},{{20,24,19,9,11},1},{{20,20},-1}}
        : std::vector<std::pair<std::vector<unsigned>,int>>{{{16},0},{{39,8},-1},{{39,32,33,34,16},1},{{40,34,19,20},1},{{19,32,34},0},{{8,33,40,22},1}};
    std::vector<PlanFrame> frames;
    for (unsigned width=1;width<=4;++width)
        for (const auto &list:lists) frames.push_back(plan_frame(vvc,width,extra,list.first,list.second));
    FormatJob job{}; job.fail_at=UINT64_MAX;
    Word status=~Word(0), address=reinterpret_cast<std::uintptr_t>(&job);
    for (const auto &f:frames) {
        job.count=0;
        bench::require(kernel(f.bytes.data(),f.bytes.size(),f.width,extra,address,&status) && !status &&
                       job.count==f.expected.size(),"incorrect grow count or result");
        for (std::size_t i=0;i<job.count;++i) {
            const auto &a=job.events[i],&b=f.expected[i];
            bench::require(a.at==b.at && a.size==b.size && a.extra==b.extra,"incorrect NAL or parameter insertion");
        }
    }
    const auto &first=frames.front();
    job.count=0; job.fail_at=0;
    bench::require(kernel(first.bytes.data(),first.bytes.size(),first.width,extra,address,&status) &&
                   status==Word(-12) && !job.count,"host allocation error lost");
    status=37; job.fail_at=UINT64_MAX;
    bench::require(!kernel(first.bytes.data(),first.bytes.size()-1,first.width,extra,address,&status) &&
                   status==37 && !job.count,"truncated NAL changed the output");
    return bench::measure(s,[&](Word i) {
        const auto &f=frames[(s.seed+i)%frames.size()]; job.count=0;
        const bool ok=kernel(f.bytes.data(),f.bytes.size(),f.width,extra,address,&status);
        return job.count+job.events[0].extra+status+ok;
    });
}
}
