#pragma once
#include "views.hpp"
#include "packet_job.h"
namespace format {
struct Nal { std::size_t body, size; unsigned kind; };
template<bool Vvc>
bool next_nal(const Byte *src, std::size_t n, std::size_t pos, Word width, Nal &nal) {
    if (width<1 || width>4 || width>n-pos) return false;
    std::size_t length=0;
    for (unsigned i=0;i<width;++i) length=length*256+src[pos+i];
    const auto body=pos+width;
    if (length<2 || length>n-body) return false;
    const unsigned kind=Vvc ? src[body+1]>>3 : (src[body]>>1)&63;
    nal={body,length,kind};
    return true;
}
template<bool Vvc>
bool packet_plan(const Byte *src,std::size_t n,Word width,Word extra,Word job,Word *status) {
    if (!admit(read(src,n),out(status))) return false;
    std::size_t insertion=SIZE_MAX, preceding=SIZE_MAX;
    for (std::size_t pos=0;pos<n;) {
        Nal nal;
        if (!next_nal<Vvc>(src,n,pos,width,nal)) return false;
        const bool candidate=Vvc ? nal.kind!=20 : (nal.kind>=32 && nal.kind<=34);
        if (candidate && preceding==SIZE_MAX) preceding=pos;
        const bool irap=Vvc ? nal.kind>=7 && nal.kind<=11 : nal.kind>=16 && nal.kind<=23;
        if (irap) { insertion=preceding==SIZE_MAX ? pos : preceding; break; }
        pos=nal.body+nal.size;
    }
    for (std::size_t pos=0;pos<n;) {
        Nal nal;
        if (!next_nal<Vvc>(src,n,pos,width,nal)) return false;
        const auto prefix=pos==insertion ? extra : 0;
        if (nal.size+4+prefix>INT32_MAX) return false;
        auto grow=Vvc ? ff_vive_vvc_grow_packet : ff_vive_hevc_grow_packet;
        Word failure;
        if (!grow(job,nal.body,nal.size,prefix,&failure)) { *status=failure; return true; }
        pos=nal.body+nal.size;
    }
    *status=0; return true;
}
}
