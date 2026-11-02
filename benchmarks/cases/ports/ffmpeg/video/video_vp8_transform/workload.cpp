// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "batches.hpp"
#include <array>
#include <fstream>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;using Transform=bool(*)(B*,size_t,B*,size_t,W,W,W,W*);
struct Block{std::array<B,512> image;std::array<B,40> coeff;int walsh,only,reverse;};
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    static constexpr std::string_view names[]={"idct-zero","idct-dc","idct-ac","walsh-zero","walsh-dc","walsh-ac","idct-dc-only","walsh-dc-only"};
    std::ifstream f("transforms.bin",std::ios::binary);require(bool(f),"missing stock VP8 transforms");
    auto fn=reinterpret_cast<Transform>(symbol);std::array<B,6> h;std::vector<Block> blocks;
    auto call=[&](Block &b,size_t cap,W &out){return fn(b.image.data(),512,b.coeff.data(),cap,b.walsh,b.only,b.reverse,&out);};
    while(f.read(reinterpret_cast<char*>(h.data()),h.size())){
        std::array<B,512> expected;std::array<B,32> cleared;
        f.read(reinterpret_cast<char*>(expected.data()),512);f.read(reinterpret_cast<char*>(cleared.data()),32);
        require(f.good()&&h[0]<8,"truncated VP8 transform capture");if(settings.shape!=names[h[0]])continue;
        Block b{};b.walsh=(h[0]>=3&&h[0]<=5)||h[0]==7;b.only=h[0]>=6;b.reverse=h[1];b.coeff.fill(0xa5);
        uint32_t state=uint32_t(h[2])|(uint32_t(h[3])<<8)|(uint32_t(h[4])<<16)|(uint32_t(h[5])<<24);
        auto random=[&]{state^=state<<13;state^=state>>17;state^=state<<5;return state;};
        for(auto &v:b.image)v=random();
        int distribution=b.only?1:h[0]%3;
        for(int i=0;i<16;++i){
            int v=int(random()%511)-255;
            if(!distribution||(distribution==1&&i)||(distribution==2&&i%3==1))v=0;
            b.coeff[2*i]=v;b.coeff[2*i+1]=v>>8;
        }
        auto actual=b;auto expected_coeff=b.coeff;std::copy(cleared.begin(),cleared.end(),expected_coeff.begin());W count=0xfeed;
        require(call(actual,32,count)&&count==16&&actual.image==expected&&actual.coeff==expected_coeff,"stock VP8 transform differs");
        count=0xfeed;require(!call(actual,31,count)&&count==0xfeed&&actual.image==expected&&actual.coeff==expected_coeff,"short VP8 transform changed state");
        blocks.push_back(b);
    }
    require(blocks.size()==8,"incomplete VP8 transform class");
    std::array<Block,64> slots;
    return video::batches(settings,64,[&](size_t j,W i){slots[j]=blocks[i%8];},[&](size_t j){W count;auto &b=slots[j];
        require(call(b,32,count),"VP8 transform refused");return count+b.image[b.walsh?0:4];});
}
