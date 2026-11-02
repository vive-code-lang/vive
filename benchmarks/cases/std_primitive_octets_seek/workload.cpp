#include "bench.hpp"
#include <array>
#include <vector>
using Byte=std::uint8_t;
using Word=std::uint64_t;
using Kernel=bool(*)(const Byte *,std::size_t,Word,Word,Word,Word,Word,Word *);

bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto seek=reinterpret_cast<Kernel>(symbol);
    constexpr unsigned size=8192,start=2,skip=3,last=size-3,count=last-4;
    constexpr unsigned distances[]={255,256,257,1791,1792,1793,3839,3840,3841,7935,7936,7937};
    const bool reverse=s.shape.substr(0,7)=="reverse",hit=s.shape.find("hit")!=s.shape.npos;
    const Word target=hit ? 165 : 163;
    std::array<std::vector<Byte>,std::size(distances)> inputs;
    Word result=UINT64_MAX;
    auto call=[&](unsigned i){return seek(inputs[i].data(),size,start,skip,count,target,reverse,&result);};
    for (unsigned i=0;i<inputs.size();++i) {
        auto &bytes=inputs[i];bytes.assign(size,164);
        const unsigned pos=last-distances[i];
        bytes[0]=bytes[last+1]=165; bytes[pos-1]=bytes[pos]=165;
        result=UINT64_MAX;
        require(call(i)==hit && result==(hit ? pos-(reverse?0:1)-start-skip : UINT64_MAX),
                "wrong nested slice search position or changed refusal result");
    }
    return measure(s,[&](Word i){const auto ok=call((i+s.seed)%inputs.size());return result+ok;});
}
