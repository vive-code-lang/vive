// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,B*,size_t,W,W,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    const std::vector<B> corpus{std::istreambuf_iterator<char>(file),{}};
    const W channels=settings.shape.back()-'0',triple=settings.shape.front()=='3',group=channels<<triple;
    constexpr size_t packet=97;
    const size_t samples=(packet/group)*6,pcm=samples*2,record=20+pcm;
    require(corpus.size()==packet+channels*record,"missing MACE packet history");
    std::vector<B> out(pcm+1,0xb3);
    std::array<B,10> state;W wrote=17;
    auto initial=[&](size_t c){return corpus.data()+packet+c*record;};
    auto call=[&](size_t n,size_t cap,size_t span,W channel){
        return run(corpus.data(),n,out.data(),cap,state.data(),span,channels,channel,triple,&wrote);
    };
    for(size_t c=0;c<channels;++c){
        std::copy_n(initial(c),10,state.begin());wrote=17;std::fill(out.begin(),out.end(),0xb3);
        require(!call(packet,pcm-1,10,c)&&!call(packet,pcm,9,c)&&!call(packet,pcm,10,channels),"invalid MACE extent or channel admitted");
        if(group>1)require(!call(group-1,pcm,10,c),"incomplete MACE group admitted");
        require(wrote==17&&std::equal(state.begin(),state.end(),initial(c))
                &&std::all_of(out.begin(),out.end(),[](B x){return x==0xb3;}),"refusal published MACE samples or predictors");
        require(call(packet,pcm,10,c)&&wrote==samples&&std::equal(out.begin(),out.begin()+pcm,initial(c)+10)
                &&std::equal(state.begin(),state.end(),initial(c)+10+pcm)&&out.back()==0xb3,"stock MACE PCM or state differs");
    }
    return measure(settings,[&](W i){W c=(i+settings.seed)%channels;std::copy_n(initial(c),10,state.begin());
        call(packet,pcm,10,c);return wrote+state[i%10]+out[i%pcm];});
}
