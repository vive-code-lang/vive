// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    auto run=reinterpret_cast<bool(*)(const B*,size_t,B*,size_t,W,W*)>(symbol);
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    std::vector<B> fixture{std::istreambuf_iterator<char>(file),{}};
    require(fixture.size()>=8,"missing stock FLAC subframe");
    auto field=[&](size_t at){return size_t(fixture[at])|size_t(fixture[at+1])<<8|size_t(fixture[at+2])<<16|size_t(fixture[at+3])<<24;};
    const size_t count=field(0),end=field(4),size=(end+7)/8;
    const B *src=fixture.data()+8,*pcm=src+size;std::vector<B> dst(count*2+8,0xbd);
    require(fixture.size()==8+size+count*2,"short FLAC oracle");
    W next=81;
    for(size_t n:{size_t(0),size/2,size-1})
        require(!run(src,n,dst.data(),count*2,count,&next)&&next==81,"partial Rice subframe accepted");
    require(!run(src,size,dst.data(),count*2-1,count,&next)&&next==81,"short sample plane accepted");
    require(std::all_of(dst.begin(),dst.end(),[](B b){return b==0xbd;}),"refused subframe changed output");
    require(run(src,size,dst.data(),count*2,count,&next)&&next==end,"wrong Rice cursor");
    require(std::equal(pcm,pcm+2*count,dst.begin()),"stock decoded PCM differs");
    require(std::all_of(dst.begin()+2*count,dst.end(),[](B b){return b==0xbd;}),"PCM guard overwritten");
    return measure(settings,[&](W i){run(src,size,dst.data(),count*2,count,&next);return next+dst[(i+settings.seed)%(count*2)];});
}
