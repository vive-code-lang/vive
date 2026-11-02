#include "ranges.hpp"
#include <cstring>
using namespace video;
static bool fits(size_t n,word at,word pitch,bool reverse,word rows,word width){
    if(at>n || !rows)return at<=n;
    if(width>n-at)return false;
    return rows==1 || pitch<=(reverse?at:n-at-width)/(rows-1);
}
template<int U> static int get(const byte *p){if constexpr(U==1)return *p;else return p[0]|p[1]<<8;}
template<int U> static void work(const byte *s,byte *d,std::ptrdiff_t step,int w,size_t h,int x,int y,bool blend){
    for(size_t row=0;row<h;++row){if(!x&&!y&&!blend)std::memcpy(d,s,w*U);
        else for(int i=0;i<w;++i){auto p=s+i*U;int top=(8-x)*get<U>(p)+x*get<U>(p+(x?U:0));
            const byte *q=y?p+step:p;int bottom=(8-x)*get<U>(q)+x*get<U>(q+(x?U:0));
            int v=((8-y)*top+y*bottom+32)>>6;if(blend)v=(v+get<U>(d+i*U)+1)>>1;
            d[i*U]=v;if constexpr(U==2)d[i*U+1]=v>>8;}
        if(row+1<h){s+=step;d+=step;}
    }
}
extern "C" bool cpp_video_chroma(const byte*s,size_t n,byte*d,size_t cap,word so,word off,word stride,word depth,word w,word h,word x,word y,word avg,word*out){
    if(!admitted(read(s,n),write(d,cap),result(out)) || x>7||y>7||avg>1||depth>14||!((1u<<depth)&0x5700)||!(w==2||w==4||w==8))return false;
    word u=depth==8?1:2,pitch=stride>>63?-stride:stride;bool rev=stride>>63;
    if(h && (pitch%u || pitch<w*u || (y && h==UINT64_MAX)))return false;
    if(!fits(n,so,pitch,rev,h+(h&&y),(w+bool(x))*u)||!fits(cap,off,pitch,rev,h,w*u))return false;
    if(h){if(u==1)work<1>(s+so,d+off,static_cast<std::int64_t>(stride),w,h,x,y,avg);
        else work<2>(s+so,d+off,static_cast<std::int64_t>(stride),w,h,x,y,avg);}
    *out=w*h;return true;
}
