// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>

namespace {
using Word=std::uint64_t;
using Byte=std::uint8_t;
using Mix=bool(*)(const Word *,std::size_t,const Word *,std::size_t,const Byte *,std::size_t,Byte *,
                  std::size_t,Word,Word *,Word *);
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto fn=reinterpret_cast<Mix>(symbol);
    const bool overlap=s.shape=="overlap", overflow=s.shape=="overflow";
    require(overlap || overflow || s.shape=="success","unknown mixed span");
    std::array<Word,65> words;
    for (std::size_t i=0;i<words.size();++i) words[i]=19*i+7;
    const auto original=words;
    Byte source=37,written=0;
    Word sum=29,length=31;
    require(fn(words.data(),3,words.data()+1,2,&source,1,&written,1,0,&sum,&length) &&
            sum==33 && length==3 && written==source,"aliased readers or mixed results failed");
    for (Word mode:{1,2}) {
        sum=29; length=31; written=0;
        require(!fn(words.data(),3,words.data(),2,&source,1,&written,1,mode,&sum,&length) &&
                written==37 && sum==29 && length==31,"mixed refusal lost its byte effect");
    }
    written=0;
    auto tail=reinterpret_cast<Byte *>(words.data()+3)-1;
    require(!fn(words.data(),3,words.data()+1,2,&source,1,tail,1,0,&sum,&length) &&
            !fn(words.data(),SIZE_MAX,words.data(),2,&source,1,&written,1,0,&sum,&length) &&
            !fn(words.data(),3,words.data(),2,&source,1,&written,1,0,&sum,&sum) &&
            !fn(words.data(),3,words.data(),2,&source,1,&written,1,0,&sum,words.data()+2) &&
            !fn(words.data(),3,words.data(),0,&source,1,&written,1,0,&sum,&length) &&
            !written && sum==29 && length==31 && words==original,"mixed admission changed storage");
    return measure(s,[&](Word i) {
        auto *p=words.data()+(i & 31);
        Byte *dst=overlap ? reinterpret_cast<Byte *>(p+3)-1 : &written;
        Word first=UINT64_MAX,len=UINT64_MAX;
        const bool ok=fn(p,overflow ? SIZE_MAX : 3,p+1,2,&source,1,dst,1,0,&first,&len);
        return first+3*len+17*ok+written;
    });
}
