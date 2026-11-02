// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W*,W*);
    auto run=reinterpret_cast<Fn>(symbol);
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    std::vector<B> corpus{std::istreambuf_iterator<char>(file),{}};
    size_t pcm=settings.shape=="independent24"?2048:1024;
    require(corpus.size()>pcm+1000,"missing FLAC stereo frame");
    size_t packet=corpus.size()-pcm;std::vector<B> out(pcm+1,0xee);
    W used=51,written=51;
    auto call=[&](size_t n,size_t cap){return run(corpus.data(),n,out.data(),cap,&written,&used);};
    require(!call(packet-1,pcm)&&!call(packet,pcm-1),"short FLAC frame or plane accepted");
    corpus[packet-1]^=128;require(!call(packet,pcm),"FLAC footer CRC ignored");corpus[packet-1]^=128;
    require(used==51&&written==51&&std::all_of(out.begin(),out.end(),[](B b){return b==0xee;}),"refused FLAC wrote PCM or lengths");
    require(call(packet,pcm)&&written==pcm&&used==packet&&std::equal(out.begin(),out.begin()+pcm,corpus.begin()+packet)&&out.back()==0xee,"stock interleaved stereo differs");
    return measure(settings,[&](W i){call(packet,pcm);return used+written+out[(i+settings.seed)%pcm];});
}
