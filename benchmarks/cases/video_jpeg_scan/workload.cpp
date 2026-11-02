// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <algorithm>
#include <fstream>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
using Unescape=bool(*)(const B*,size_t,B*,size_t,W,W*,W*);
struct Segment {std::vector<B> src,dst;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    auto decode=reinterpret_cast<Unescape>(symbol);
    std::ifstream f("fixtures/scans.tsv");require(bool(f),"missing JPEG scan structure");
    std::vector<Segment> segments;std::string family;int offset,length,marker,n;
    bool ls=settings.shape!="mxpeg";
    while(f>>family>>offset>>length>>marker>>n){
        std::vector<int> ff(length,0);
        for(int i=0;i<n;++i){int pos,count;f>>pos>>count;ff[pos]=count;}
        if(family!=settings.shape)continue;
        Segment s;std::vector<B> bits;
        auto append=[&](int v,int width){for(int bit=width-1;bit>=0;--bit)bits.push_back((v>>bit)&1);};
        for(int i=0;i<length;++i){
            int value=(47*i+17*(i>>2)+offset)%255;
            if(!ff[i]){s.src.push_back(value);append(value,8);continue;}
            int count=ff[i],tag=ls?value%128:0;
            s.src.insert(s.src.end(),count,255);s.src.push_back(tag);
            append(255,8);if(ls)append(tag,7);i+=count;
        }
        s.src.push_back(255);s.src.push_back(marker);
        s.dst.resize(s.src.size()+64+8,0xa5);
        std::vector<B> expected=s.dst;
        const size_t size=(bits.size()+7)/8;
        std::fill(expected.begin(),expected.begin()+size+64,0);
        for(size_t i=0;i<bits.size();++i)expected[i/8]|=bits[i]<<(7-i%8);
        W used=0xfeed,written=0xfeed;
        require(decode(s.src.data(),s.src.size(),s.dst.data(),s.dst.size()-8,ls,&used,&written) &&
                used==W(length+(marker>=208&&marker<=215?2:0)) && written==size && s.dst==expected,"JPEG scan or padding differs");
        used=written=0xfeed;
        require(!decode(s.src.data(),s.src.size(),s.dst.data(),s.dst.size()-9,ls,&used,&written) &&
                used==0xfeed && written==0xfeed && s.dst==expected,"short JPEG scan output changed");
        segments.push_back(std::move(s));
    }
    require(segments.size()==16,"incomplete scan distribution");
    return measure(settings,[&](W i){
        auto &s=segments[(i+settings.seed)%segments.size()];W used,written;
        require(decode(s.src.data(),s.src.size(),s.dst.data(),s.dst.size()-8,ls,&used,&written),"scan refused");
        return used+written+s.dst[i%written];
    });
}
