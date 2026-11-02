#include "bench.hpp"
#include "views.hpp"
#include <algorithm>
#include <vector>
using namespace format;
using Kernel=bool (*)(Word,Word,Word,Word *,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);struct Call{Word incoming,staged,target,action,used;};std::vector<Call> tape;
    const bool film=s.shape=="aligned";
    auto capture=[&](Word input){Word staged=0,output=0;
        auto endpoint=[](Word i){return (i*96000*1001+15000)/30000;};
        auto target=[&]{return film?Word(36000):s.shape=="split"?Word(768):s.shape=="append"?Word(49152):12*(endpoint(output+1)-endpoint(output));};
        while(input){const Word packet=std::min<Word>(input,film?36000:98304);input-=packet;Word pending=packet;
            tape.push_back({0,staged,target(),0,0});
            while(pending){const Word goal=target(),take=std::min(pending,goal-staged);
                const Word action=staged?2:pending<goal?1:pending==goal?4:3;
                tape.push_back({pending,staged,goal,action,take});pending-=take;staged+=take;
                if(staged==goal){staged=0;++output;}
            }
        }
    };
    // Preserve the complete short process and the first six large-process input packets.
    capture(72000);capture(film?6*36000:6*98304);
    Word action=0,used=0;auto plan=[&](Call c){return f(c.incoming,c.staged,c.target,&action,&used);};
    for(auto c:tape)require(plan(c)&&action==c.action&&used==c.used,"PCM rechunk action or amount");
    return measure(s,[&](Word i){return plan(tape[(i+s.seed)%tape.size()])+action+used;});
}
