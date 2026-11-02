#include "ranges.hpp"
#include <cstring>
using namespace video;
extern "C" bool cpp_video_cyuv(const byte*p,size_t n,byte*y,size_t yn,byte*u,size_t un,byte*v,size_t vn,word w,word h,word row,word mode,word aura){
    if(!admitted(read(p,n),write(y,yn),write(u,un),write(v,vn))||!w||w%4||w>INT32_MAX||h>INT32_MAX||row>=h)return false;
    if(mode==1){word size=2*w,off=(h-1-row)*size;if(yn!=size||off>n||size>n-off)return false;std::memcpy(y,p+off,size);return true;}
    word groups=w/4,size=groups*3,off=48+row*size;
    if(mode||aura>1||yn!=w||un!=groups||vn!=groups||off>n||size>n-off)return false;
    const byte*yt=p+(aura?16:0),*ut=p+(aura?32:16),*vt=p+32;
    byte yy=0,uu=0,vv=0;
    for(size_t i=0;i<groups;++i){byte a=p[off++],b=p[off++],c=p[off++];
        if(i){yy+=yt[a&15];uu+=ut[a>>4];vv+=vt[b>>4];}else{yy=(a&15)<<4;uu=a&240;vv=b&240;}
        u[i]=uu;v[i]=vv;y[4*i]=yy;yy+=yt[b&15];y[4*i+1]=yy;yy+=yt[c&15];y[4*i+2]=yy;yy+=yt[c>>4];y[4*i+3]=yy;
    }return true;
}
