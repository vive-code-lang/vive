// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"

namespace {
using Word=std::uint64_t;
using Byte=std::uint8_t;
using Frame=bool(*)(const Byte *,std::size_t,Byte *,std::size_t,Word,Word,Word,Word,Word *,Word *);
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto fn=reinterpret_cast<Frame>(symbol);
    const bool alias=s.shape=="alias",refused=s.shape=="refused";
    require(alias || refused || s.shape=="success","unknown byte result frame");
    Byte src=37,dst=0;
    Word pcm=9,consumed=11;
    require(fn(&src,1,&dst,1,7,48000,16,UINT64_MAX,&pcm,&consumed) &&
            dst==7 && pcm==0x100000001 && consumed==0x200000001,"byte result order or wrap mismatch");
    for (Word rate:{0,1}) {
        dst=5; pcm=9; consumed=11;
        require(!fn(&src,1,&dst,1,31,rate,16,7,&pcm,&consumed) && dst==31 && pcm==9 && consumed==11,
                "partial byte frame result published or write lost");
    }
    dst=0;
    require(!fn(&src,1,&dst,1,2,48000,16,0,&pcm,&pcm) &&
            !fn(&src,1,&src,1,2,48000,16,0,&pcm,&consumed) &&
            !fn(&src,1,&dst,1,256,48000,16,0,&pcm,&consumed) && src==37 && dst==0 && pcm==9 && consumed==11,
            "byte frame admission changed outputs");
    require(fn(nullptr,0,nullptr,0,UINT64_MAX,2,0,0,&pcm,&consumed),"empty byte views rejected");
    return measure(s,[&](Word i) {
        Word first=UINT64_MAX,second=UINT64_MAX;
        const bool ok=fn(&src,1,&dst,1,i&255,refused ? 0 : 48000,16,i&31,&first,alias ? &first : &second);
        return first+3*second+17*ok+dst;
    });
}
