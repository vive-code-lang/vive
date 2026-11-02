// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
bench::Sample bench::exercise(void *symbol,const Settings &settings){
    using Fn=bool(*)(const B*,size_t,B*,size_t,W,W*);
    auto run=reinterpret_cast<Fn>(symbol);W mode=std::stoul(std::string(settings.shape));
    constexpr unsigned input[]={1,2,2,2,4,2,3},output[]={1,2,2,2,4,3,2};
    // The zero-call DAUD check visits every input word in the odd-stride sequence.
    const size_t samples = mode == 5 && settings.calls == 0 ? 65536 : 1024;
    std::vector<B> src(samples*input[mode]),expected(samples*output[mode]),out(expected.size()+1,0xca);
    for(size_t i=0;i<samples;++i){
        unsigned sample=(i*40503+19)&65535;
        unsigned reversed=0;for(unsigned bit=0;bit<16;++bit)reversed|=((sample>>bit)&1)<<(15-bit);
        unsigned wide=sample<<16,wire=reversed<<4;
        if(mode==0){src[i]=sample>>8;expected[i]=src[i]^128;}
        else if(mode==4){for(unsigned b=0;b<4;++b){src[4*i+b]=B(wide>>(8*b));expected[4*i+3-b]=B((wide^0x80000000u)>>(8*b));}}
        else if(mode==6){for(unsigned b=0;b<3;++b)src[3*i+2-b]=B((wire|(i&15))>>(8*b));expected[2*i]=B(sample);expected[2*i+1]=B(sample>>8);}
        else{src[2*i]=B(sample);src[2*i+1]=B(sample>>8);
            if(mode==5){for(unsigned b=0;b<3;++b)expected[3*i+2-b]=B(wire>>(8*b));}
            else if(mode==1){expected[2*i]=src[2*i];expected[2*i+1]=src[2*i+1];}
            else{expected[2*i]=B((sample>>8)^(mode==3?128:0));expected[2*i+1]=B(sample);}}
    }
    W wrote=101;auto call=[&](size_t len,size_t cap){return run(src.data(),len,out.data(),cap,mode,&wrote);};
    require(!call(src.size(),expected.size()-1)&&wrote==101,"short PCM capacity admitted");
    if(input[mode]>1)require(!call(src.size()-1,expected.size())&&wrote==101,"partial PCM lane admitted");
    require(std::all_of(out.begin(),out.end(),[](B x){return x==0xca;}),"refused PCM map wrote data");
    require(call(src.size(),expected.size())&&wrote==expected.size()&&std::equal(expected.begin(),expected.end(),out.begin())&&out.back()==0xca,"PCM wire samples differ");
    return measure(settings,[&](W i){call(src.size(),expected.size());return wrote+out[(i+settings.seed)%wrote];});
}
