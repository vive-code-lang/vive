// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
namespace {
using namespace video;
int six(int a,int b,int c,int d,int e,int f) { return a+f-5*(b+e)+20*(c+d); }
template<int Unit>
void predict(const byte *origin, std::ptrdiff_t stride, byte *dst, byte *scratch,
             int side,int depth,int fx,int fy) {
    auto get = [&](int x,int y) { const byte *p=origin + y*stride + x*Unit;
        if constexpr (Unit == 1) return int(*p); else return int(p[0] | p[1]<<8); };
    auto raw = [&](int x,int y,int dx,int dy) {
        return six(get(x-2*dx,y-2*dy),get(x-dx,y-dy),get(x,y),
                   get(x+dx,y+dy),get(x+2*dx,y+2*dy),get(x+3*dx,y+3*dy));
    };
    auto clip = [&](int v,int shift) { return std::clamp((v+(1<<(shift-1)))>>shift,0,(1<<depth)-1); };
    const bool center = fx && fy && (fx==2 || fy==2);
    if(center) for(int y=-2;y<side+3;++y) for(int x=0;x<side;++x){
        std::int32_t a=raw(x,y,1,0); std::memcpy(scratch+4*((y+2)*side+x),&a,4);
    }
    auto line = [&](int x,int y) { std::int32_t a; std::memcpy(&a,scratch+4*((y+2)*side+x),4); return int(a); };
    auto half = [&](int x,int y,int dx,int dy){return clip(raw(x,y,dx,dy),5);};
    auto mean = [](int a,int b){return (a+b+1)>>1;};
    for(int y=0;y<side;++y)for(int x=0;x<side;++x){
        int v;
        if(!(fx|fy)) v=get(x,y);
        else if(!fx || !fy){
            int dx=fx!=0,dy=fy!=0,f=fx+fy;
            v=half(x,y,dx,dy);
            if(f!=2) v=mean(v,get(x+(f==3)*dx,y+(f==3)*dy));
        } else if(center) {
            v=clip(six(line(x,y-2),line(x,y-1),line(x,y),line(x,y+1),line(x,y+2),line(x,y+3)),10);
            if(fx!=2) v=mean(v,half(x+(fx==3),y,0,1));
            else if(fy!=2) v=mean(v,half(x,y+(fy==3),1,0));
        } else v=mean(half(x,y+(fy==3),1,0),half(x+(fx==3),y,0,1));
        *dst++=static_cast<byte>(v);
        if constexpr(Unit==2) *dst++=static_cast<byte>(v>>8);
    }
}
}
extern "C" bool cpp_video_luma(const byte *src,size_t n,byte *dst,size_t cap,byte *scratch,size_t sn,
    word stride,word depth,word side,word x,word y,word *written) {
    if(!admitted(read(src,n),write(dst,cap),write(scratch,sn),result(written))) return false;
    if(depth>14 || ((1u<<depth)&0x5700)==0 || !(side==4 || side==8 || side==16) || x>3 || y>3) return false;
    const size_t u=depth==8 ? 1 : 2, cols=u*(side+(x?5:0)), rows=side+(y?5:0), pitch=stride>>63 ? -stride : stride;
    if(n<cols || pitch>(n-cols)/(rows-1) || cap<side*side*u || (x && y && (x==2 || y==2) && sn<4*side*(side+5))) return false;
    const auto top=y?2:0; const byte *origin=src+pitch*(stride>>63 ? rows-1-top : top)+(x?2*u:0);
    if(u==1) predict<1>(origin,static_cast<std::int64_t>(stride),dst,scratch,side,depth,x,y);
    else predict<2>(origin,static_cast<std::int64_t>(stride),dst,scratch,side,depth,x,y);
    *written=side*side; return true;
}
