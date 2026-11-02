#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;
template<size_t U> static void block(const byte*s,byte*d,word w,word h,word first,word end,word sp,word dp,bool sn,bool dn,word dir){
    for(word y0=0;y0<h;y0+=8)for(word x=first;x<end;++x){
        word sc=dir&2?w-1-x:x,dr=dn?end-1-x:x-first;
        for(word y=y0;y<std::min<word>(h,y0+8);++y){
            word sr=(bool(dir&1)!=sn)?h-1-y:y;
            std::memcpy(d+dr*dp+y*U,s+sr*sp+sc*U,U);
        }
    }
}
extern "C" bool cpp_video_transpose(const byte*s,size_t n,byte*d,size_t cap,word w,word h,word first,word end,word u,word sp,word dp,word sn,word dn,word dir,word*out){
    if(!admitted(read(s,n),write(d,cap),result(out))||!w||!h||w>INT32_MAX||h>INT32_MAX||first>end||end>w||dir>3||sn>1||dn>1||sp>0x80000000||dp>0x80000000)return false;
    if(!(u==1||u==2||u==3||u==4||u==6||u==8||u==12||u==16)||w*u>sp||h*u>dp||n<(h-1)*sp+w*u)return false;
    if(first!=end){if(cap<(end-first-1)*dp+h*u)return false;
        switch(u){case 1:block<1>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 2:block<2>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 3:block<3>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 4:block<4>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 6:block<6>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 8:block<8>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 12:block<12>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;case 16:block<16>(s,d,w,h,first,end,sp,dp,sn,dn,dir);break;}
    }*out=(end-first)*h*u;return true;
}
