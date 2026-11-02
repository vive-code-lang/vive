// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>
using B=std::uint8_t;using W=std::uint64_t;
namespace {
struct Reader {
    const B *src; size_t size,byte=0; W cache=0; unsigned held=0;
    void fill(){while(byte<size && held<=56){cache=cache<<8|src[byte++];held+=8;}}
    bool read(unsigned width,W &v){
        if(held<width)fill();
        if(held<width)return false;
        held-=width;v=(cache>>held)&((W(1)<<width)-1);return true;
    }
    bool unary(W &zeros){
        zeros=0;
        for(;;){
            if(!held)fill();
            if(!held)return false;
            const W window=cache<<(64-held);
            if(window){unsigned n=__builtin_clzll(window);zeros+=n;held-=n+1;return true;}
            zeros+=held;held=0;
        }
    }
};
}
extern "C" bool cpp_audio_flac_rice(const B *src,size_t len,B *dst,size_t cap,W count,W *next){
    if(!count||count>65535||cap<2*count||!len||(src[0]!=16&&src[0]!=18))return false;
    const bool first=src[0]==18;Reader r{src,len,1};
    std::vector<std::int16_t> samples(count);
    W field;
    if(first){if(!r.read(16,field))return false;samples[0]=std::int16_t(field);}
    if(!r.read(6,field)||field)return false;
    W k;if(!r.read(4,k)||k>=15)return false;
    for(size_t i=first;i<count;++i){
        W q,rem;if(!r.unary(q)||!r.read(k,rem)||q>(0xfffffffeu>>k))return false;
        const W z=(q<<k)+rem;
        if(z>0xfffffffeu)return false;
        std::int64_t val=std::int64_t(z>>1) ^ -std::int64_t(z&1);
        if(first)val+=samples[i-1];
        if(val<-32768||val>32767)return false;
        samples[i]=val;
    }
    for(size_t i=0;i<count;++i){auto x=std::uint16_t(samples[i]);dst[2*i]=x;dst[2*i+1]=x>>8;}
    *next=r.byte*8-r.held;return true;
}
