// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <fstream>
using B=std::uint8_t;
using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings) {
    using Fn=bool(*)(B*,size_t,const B*,size_t,const B*,size_t,B*,size_t,B*,size_t,B*,size_t,W*,W*);
    auto imdct=reinterpret_cast<Fn>(symbol);
    constexpr size_t plane=2304, row=5*plane+72+4;
    std::array<std::array<B,row>,2> captures;
    std::array<B,1280> windows;
    std::ifstream file("granules.bin",std::ios::binary);
    require(bool(file.read(reinterpret_cast<char*>(windows.data()),windows.size())
                     .read(reinterpret_cast<char*>(captures.data()),sizeof captures)),"missing stock long granules");
    std::array<B,plane+2> prefix,pcm,next;
    std::array<B,146> scratch;
    prefix.fill(0xcd);pcm.fill(0xcd);next.fill(0xcd);scratch.fill(0xcd);
    W active=47,longs=49;
    const std::array<size_t,6> lengths{plane,plane,1280,144,plane,plane};
    auto call=[&](size_t index,const std::array<size_t,6> &size) {
        auto p=captures[index].data();
        std::copy_n(p,plane,prefix.data()+1);
        return imdct(prefix.data()+1,size[0],p+plane,size[1],windows.data(),size[2],scratch.data()+1,size[3],
                     pcm.data()+1,size[4],next.data()+1,size[5],&active,&longs);
    };
    for (size_t i=0;i<lengths.size();++i) {
        auto short_view=lengths;--short_view[i];
        require(!call(0,short_view)&&active==47&&longs==49,"short granule admitted");
        require(std::equal(prefix.begin()+1,prefix.end()-1,captures[0].begin()),"refused granule mutated spectrum");
    }
    auto untouched=[](B x){return x==0xcd;};
    require(std::all_of(pcm.begin(),pcm.end(),untouched)&&std::all_of(next.begin(),next.end(),untouched)
        &&std::all_of(scratch.begin(),scratch.end(),untouched),"refused granule wrote a plane");
    for (size_t i=0;i<captures.size();++i) {
        const B *expected=captures[i].data()+plane*2;
        require(call(i,lengths)&&active==expected[3*plane+72]&&longs==active,"wrong number of active bands");
        require(std::equal(prefix.begin()+1,prefix.end()-1,expected),"wrong post-transform spectrum");
        require(std::equal(pcm.begin()+1,pcm.end()-1,expected+plane),"wrong long PCM");
        require(std::equal(next.begin()+1,next.end()-1,expected+2*plane),"wrong long overlap");
        require(std::equal(scratch.begin()+1,scratch.begin()+73,expected+3*plane),"wrong long scratch");
    }
    require(prefix.front()==0xcd&&prefix.back()==0xcd&&pcm.front()==0xcd&&pcm.back()==0xcd&&next.front()==0xcd
            &&next.back()==0xcd&&scratch.front()==0xcd&&std::all_of(scratch.begin()+73,scratch.end(),untouched),"granule exceeded output");
    return measure(settings,[&](W i){call((i+settings.seed)%captures.size(),lengths);return active+longs+pcm[1+i%plane];});
}
