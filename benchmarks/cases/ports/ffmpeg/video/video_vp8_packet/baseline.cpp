// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
static unsigned le24(const byte *p){return p[0]+(unsigned(p[1])<<8)+(unsigned(p[2])<<16);}
static void put(byte *p,unsigned value){for(int i=0;i<4;++i)p[i]=value>>(8*i);}
extern "C" bool cpp_video_vp8_packet(const byte *p,size_t n,byte *dst,size_t nd,word count,word *key,word *version,word *show,
                                      word *width,word *height,word *start,word *size,word *wrote){
    if(!admitted(read(p,n),write(dst,nd),result(key),result(version),result(show),result(width),result(height),result(start),result(size),result(wrote))||
       !count||count>8||(count&(count-1))||nd<count*8||n<3)return false;
    unsigned tag=le24(p),part=tag>>5;bool intra=!(tag&1);unsigned at=intra?10:3,w=0,h=0;
    if(!part||size_t(at)+part>=n)return false;
    if(intra){
        if(le24(p+3)!=0x2a019d)return false;
        w=(p[6]+256*p[7])&0x3fff;h=(p[8]+256*p[9])&0x3fff;if(!w||!h)return false;
    }
    size_t table=at+part,data=table+3*(count-1);
    if(data>n)return false;
    for(size_t i=0;i<count;++i){
        size_t len=i+1==count?n-data:le24(p+table+3*i);if(len>n-data)return false;
        put(dst+8*i,data);put(dst+8*i+4,len);data+=len;
    }
    *key=intra;*version=(tag>>1)&7;*show=(tag>>4)&1;*width=w;*height=h;*start=at;*size=part;*wrote=count*8;return true;
}
