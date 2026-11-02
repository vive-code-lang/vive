// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>

namespace {
using U=std::uint32_t; using B=std::uint8_t;
U get(const B *p) { return U(p[0])|(U(p[1])<<8)|(U(p[2])<<16)|(U(p[3])<<24); }
void put(B *p,U x) { for (unsigned i=0;i<4;++i) p[i]=x>>(8*i); }
U advance(B *weight,U delta,U prediction,U residual,bool narrow,bool clip) {
    auto w=get(weight);
    const std::int64_t product=std::int64_t(std::int32_t(w))*std::int32_t(prediction)+512;
    const U result=residual+U(narrow ? std::int32_t(product)>>10 : product>>10);
    if (prediction && residual) {
        w += (prediction^residual)&0x80000000u ? -delta : delta;
        if (clip) w=std::clamp(std::int32_t(w),-1024,1024);
        put(weight,w);
    }
    return result;
}
U ordinary(B *pass,unsigned side,int term,unsigned pos,U input,bool narrow) {
    B *hist=pass+16+32*side;
    unsigned slot=(pos+term)&7;
    U value=get(hist+4*pos);
    if (term>8) {
        U a=get(hist),b=get(hist+4);
        value=(term&1) ? 2*a-b : U(std::int32_t(3*a-b)>>1);
        put(hist+4,a); slot=0;
    }
    U result=advance(pass+8+4*side,get(pass),value,input,narrow,false);
    put(hist+4*slot,result);
    return result;
}
void decorrelate(B *pass,unsigned pos,bool stereo,bool narrow,U &l,U &r) {
    const int term=std::int32_t(get(pass+4));
    if (!stereo || term>0) {
        l=ordinary(pass,0,term,pos,l,narrow);
        if (stereo) r=ordinary(pass,1,term,pos,r,narrow);
    } else if (term==-1) {
        l=advance(pass+8,get(pass),get(pass+16),l,narrow,true);
        r=advance(pass+12,get(pass),l,r,narrow,true);
        put(pass+16,r);
    } else {
        r=advance(pass+12,get(pass),get(pass+48),r,narrow,true);
        const U previous=term==-3 ? get(pass+16) : r;
        if (term==-3) put(pass+16,r);
        l=advance(pass+8,get(pass),previous,l,narrow,true);
        put(pass+48,l);
    }
}
}
extern "C" bool cpp_audio_wv_predict(B *state,std::size_t n,const B *in,std::size_t len,
    B *out,std::size_t cap,std::uint64_t terms,std::uint64_t stereo,std::uint64_t narrow,
    std::uint64_t joint,std::uint64_t *final) {
    if(stereo>1||terms>16||80*terms>n||len>cap||len%(4*(1+stereo)))return false;
    U crc=UINT32_MAX;unsigned pos=0;
    for(std::size_t i=0;i<len;i+=4*(1+stereo)) {
        U l=get(in+i),r=stereo?get(in+i+4):0;
        for(std::size_t t=0;t<terms;++t) decorrelate(state+80*t,pos,stereo,narrow,l,r);
        if(stereo && narrow && std::abs(std::int64_t(std::int32_t(l)))+std::abs(std::int64_t(std::int32_t(r)))>524288) return false;
        if(!stereo && !terms) l=0;
        if(stereo && joint){r-=U(std::int32_t(l)>>1);l+=r;}
        put(out+i,l);crc=3*crc+l;
        if(stereo){put(out+i+4,r);crc=3*crc+r;}
        pos=(pos+1)&7;
    }
    *final=crc;return true;
}
