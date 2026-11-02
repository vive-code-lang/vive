#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_cue(Byte *dst,std::size_t n,Word track,Word ticks,Word segment_size,
        Word cluster_start,Word cluster_size,Word block_start,Word *written) {
    if (!admit(write(dst,n),out(written)) || !track || ticks>INT64_MAX ||
        cluster_start<segment_size || cluster_start-segment_size<8 || cluster_size<cluster_start ||
        block_start<cluster_size || block_start-cluster_size<8) return false;
    std::size_t cursor=0;
    auto byte=[&](Byte value) { if (cursor==n) return false; dst[cursor++]=value; return true; };
    auto field=[&](Byte id,Word value) {
        unsigned width=1; for (Word v=value>>8;v;v>>=8) ++width;
        if (!byte(id) || !byte(Byte(0x80|width)) || width>n-cursor) return false;
        for (unsigned i=width;i;--i) dst[cursor++]=Byte(value>>((i-1)*8));
        return true;
    };
    if (!byte(0xbb) || !byte(0x80) || !field(0xb3,ticks) || !byte(0xb7)) return false;
    const auto positions=cursor;
    if (!byte(0x80) || !field(0xf7,track) || !field(0xf1,cluster_start-segment_size-8) ||
        !field(0xf0,block_start-cluster_size-8)) return false;
    dst[positions]=Byte(0x80|(cursor-positions-1));
    dst[1]=Byte(0x80|(cursor-2)); *written=cursor; return true;
}
