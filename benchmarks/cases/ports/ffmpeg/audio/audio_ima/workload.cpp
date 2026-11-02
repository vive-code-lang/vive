// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    auto run=reinterpret_cast<bool(*)(const B*,size_t,B*,size_t,W,W,W*)>(symbol);
    const size_t ch=settings.shape.front()-'0',block=std::stoul(std::string(settings.shape.substr(2)));
    const size_t per=1+8*(block/(4*ch)-1),plane=2*per,stride=block+ch*plane;
    std::ifstream file(std::string(settings.shape)+".bin",std::ios::binary);
    std::vector<B> corpus{std::istreambuf_iterator<char>(file),{}},out(plane+8,0x5c);
    require(corpus.size()==4*stride,"missing original IMA block");
    W written=9;
    for(size_t i=0;i<4;++i)for(size_t side=0;side<ch;++side){
        const B *in=corpus.data()+i*stride,*want=in+block+side*plane;
        require(run(in,block,out.data(),plane,ch,side,&written)&&written==plane,"bad IMA extent");
        require(std::equal(want,want+plane,out.begin()),"registered stock IMA PCM mismatch");
    }
    std::fill(out.begin(),out.end(),0x5c);written=99;
    require(!run(corpus.data(),block-1,out.data(),plane,ch,0,&written)&&!run(corpus.data(),block,out.data(),plane-1,ch,0,&written),"partial IMA data accepted");
    std::vector<B> bad(corpus.begin(),corpus.begin()+block);bad[4*(ch-1)+2]=89;
    require(!run(bad.data(),block,out.data(),plane,ch,0,&written)&&written==99,"bad predictor header accepted");
    require(std::all_of(out.begin(),out.end(),[](B x){return x==0x5c;}),"refused IMA block changed PCM");
    return measure(settings,[&](W i){
        const W j=i+settings.seed;
        run(corpus.data()+(j%4)*stride,block,out.data(),plane,ch,(j/4)%ch,&written);
        return written+out[i%plane];
    });
}
