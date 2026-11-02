// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
using B=std::uint8_t;
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    using Fn=bool(*)(const B*,size_t,const B*,size_t,const B*,size_t,B*,size_t,B*,size_t,B*,size_t,W*);
    auto imdct=reinterpret_cast<Fn>(symbol);
    std::array<std::array<B,684>,4> captures;
    std::ifstream file("bands.bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(captures.data()),sizeof captures)),"missing stock IMDCT bands");
    std::array<B,146> tmp;
    std::array<B,74> pcm,next;
    tmp.fill(0xca);pcm.fill(0xca);next.fill(0xca);
    W written=81;
    const std::array<size_t,6> lengths{72,276,48,144,72,72};
    auto call=[&](size_t ix,const std::array<size_t,6> &len) {
        auto p=captures[ix].data();
        return imdct(p,len[0],p+72,len[1],p+348,len[2],tmp.data()+1,len[3],pcm.data()+1,len[4],next.data()+1,len[5],&written);
    };
    for (size_t i=0;i<lengths.size();++i) {
        auto short_view=lengths;--short_view[i];
        require(!call(0,short_view)&&written==81,"short IMDCT view accepted");
    }
    auto untouched=[](B x){return x==0xca;};
    require(std::all_of(tmp.begin(),tmp.end(),untouched)&&std::all_of(pcm.begin(),pcm.end(),untouched)
            &&std::all_of(next.begin(),next.end(),untouched),"refused IMDCT wrote output");
    for (size_t i=0;i<captures.size();++i) {
        const B *expected=captures[i].data()+396;
        require(call(i,lengths)&&written==18,"complete IMDCT refused");
        require(std::equal(tmp.begin()+1,tmp.end()-1,expected),"wrong short transform");
        require(std::equal(pcm.begin()+1,pcm.end()-1,expected+144),"wrong stock PCM");
        require(std::equal(next.begin()+1,next.end()-1,expected+216),"wrong next overlap");
    }
    require(tmp.front()==0xca&&tmp.back()==0xca&&pcm.front()==0xca&&pcm.back()==0xca&&next.front()==0xca&&next.back()==0xca,"IMDCT exceeded view");
    return measure(settings,[&](W i){call((i+settings.seed)%captures.size(),lengths);return written+pcm[1+i%72]+next[1+i%72];});
}
