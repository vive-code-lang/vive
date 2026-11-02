#pragma once
#include "bench.hpp"
#include "views.hpp"
#include <vector>
using namespace format;
using Kernel=bool (*)(const Byte *,std::size_t,Word *);
bench::Sample bench::exercise(void *symbol,const Settings &s){
    const auto f=reinterpret_cast<Kernel>(symbol);const bool wide=s.shape.rfind("wb",0)==0,repeated=s.shape.find("repeat")!=std::string::npos;
    const std::array<unsigned,10> widths=wide?std::array<unsigned,10>{18,24,33,37,41,47,51,59,61,6}:std::array<unsigned,10>{13,14,16,18,20,21,27,32,6,0};
    std::vector<Byte> ordinary,run;
    for(unsigned i=0;i<116;++i){unsigned mode=i%(9+unsigned(wide)),size=widths[mode];Byte toc=8*mode+4;
        const auto start=ordinary.size();ordinary.insert(ordinary.end(),size,0);ordinary[start]=toc;
        if(!wide && i==114)ordinary[start+1]=toc;
        run.insert(run.end(),size,toc);
    }
    Word score=0;require(f(ordinary.data(),ordinary.size(),&score) && score==26,"ordinary AMR probe score");
    require(f(run.data(),run.size(),&score) && !score,"repeated AMR probe score");
    const auto &b=repeated?run:ordinary;
    return measure(s,[&](Word){return f(b.data(),b.size(),&score)+score;});
}
