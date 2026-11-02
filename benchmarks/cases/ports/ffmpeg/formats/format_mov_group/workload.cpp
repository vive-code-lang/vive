#include "bench.hpp"
#include "views.hpp"
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word,Word *,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);Word groups=0,duration=0,size=0;
    // stsc from the original movie recipe: 55 full chunks and one short chunk.
    const std::array<Word,2> samples{258048,207360};
    require(f(samples[0],1,0,4,&groups,&duration,&size) && groups==252 && duration==1024 && size==4096,"full PCM chunk");
    require(f(samples[1],1,0,4,&groups,&duration,&size) && groups==203 && duration==1024 && size==4096,"final PCM chunk");
    require(f(512,1,0,4,&groups,&duration,&size) && groups==1 && duration==512 && size==2048,"short PCM packet");
    const bool cached=s.shape=="cached";
    auto build=[&] {
        Word packets=0,bytes=0;
        for(unsigned chunk=0;chunk<56;++chunk){
            Word remaining=samples[chunk==55];
            if(cached) f(remaining,1,0,4,&groups,&duration,&size);
            while(remaining){
                if(!cached) f(remaining,1,0,4,&groups,&duration,&size);
                const Word step=remaining<duration?remaining:duration;
                bytes+=step==duration?size:4*step;remaining-=step;++packets;
            }
        }
        return std::array<Word,2>{packets,bytes};
    };
    require(build()==std::array<Word,2>{14063,57600000},"MOV grouping dropped PCM");
    return measure(s,[&](Word){auto totals=build();return totals[0]+totals[1];});
}
