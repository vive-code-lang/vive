// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
namespace qoi {
using namespace video;
using Pixel=std::array<byte,4>;
inline unsigned hash(Pixel p){return (3*p[0]+5*p[1]+7*p[2]+11*p[3])&63;}
inline bool dims(word w,word h){return w&&h&&w<=INT32_MAX&&h<=INT32_MAX&&(w+128)*(h+128)<=0xfffffff;}
constexpr byte marker[]={0,0,0,0,0,0,0,1};
inline word be(const byte *p){return (word(p[0])<<24)|(word(p[1])<<16)|(word(p[2])<<8)|p[3];}
inline bool decode(const byte*s,size_t n,byte*d,size_t cap,word*out){
    if(!admitted(read(s,n),write(d,cap),result(out))||n<23||std::memcmp(s,"qoif",4)||std::memcmp(s+n-8,marker,8))return false;
    auto w=be(s+4),h=be(s+8);auto ch=s[12];if(!dims(w,h)||(ch!=3&&ch!=4)||s[13]>1||cap<w*h*4||w*4>0x80000000)return false;
    size_t i=14,used=0,total=w*h;Pixel pixel{0,0,0,255};std::array<Pixel,64> index{};
    while(used<total){if(i>=n-8)return false;auto op=s[i++];size_t run=1;
        if(op==254||op==255){size_t c=op==254?3:4;if(n-8-i<c)return false;std::memcpy(pixel.data(),s+i,c);i+=c;}
        else if(op<64)pixel=index[op];
        else if(op<128){for(int c=0;c<3;++c)pixel[c]+=((op>>(4-2*c))&3)-2;}
        else if(op<192){if(i==n-8)return false;int g=(op&63)-32;auto v=s[i++];pixel[0]+=g+(v>>4)-8;pixel[1]+=g;pixel[2]+=g+(v&15)-8;}
        else run=op-191;
        if(run>total-used)return false;index[hash(pixel)]=pixel;auto output=pixel;if(ch==3)output[3]=255;
        for(size_t k=0;k<run;++k)std::memcpy(d+4*(used+k),output.data(),4);used+=run;
    }
    if(i!=n-8)return false;*out=4*used;return true;
}
inline bool encode(const byte*s,size_t n,byte*d,size_t cap,word w,word h,word*out){
    if(!admitted(read(s,n),write(d,cap),result(out))||!dims(w,h)||n!=4*w*h||w*4>0x80000000||cap<23)return false;
    std::memcpy(d,"qoif",4);for(int k=0;k<4;++k){d[4+k]=w>>(24-8*k);d[8+k]=h>>(24-8*k);}d[12]=4;d[13]=0;
    size_t i=14;auto put=[&](int v){if(i==cap)return false;d[i++]=v;return true;};
    Pixel old{0,0,0,255};std::array<Pixel,64> index{};int run=0;
    for(size_t k=0;k<n;k+=4){Pixel p;std::memcpy(p.data(),s+k,4);
        if(p==old){if(++run==62){if(!put(253))return false;run=0;}continue;}
        if(run&&!put(191+run))return false;run=0;auto slot=hash(p);
        if(index[slot]==p){if(!put(slot))return false;}
        else{index[slot]=p;const byte r=p[0]-old[0],g=p[1]-old[1],b=p[2]-old[2];
            byte dr=r+2,dg=g+2,db=b+2,gr=g+32,rg=r-g+8,bg=b-g+8;
            if(p[3]==old[3] && dr<4&&dg<4&&db<4){if(!put(64+16*dr+4*dg+db))return false;}
            else if(p[3]==old[3]&&gr<64&&rg<16&&bg<16){if(!put(128+gr)||!put(16*rg+bg))return false;}
            else{int c=p[3]==old[3]?3:4;if(!put(c==3?254:255))return false;for(int j=0;j<c;++j)if(!put(p[j]))return false;}
        }
        old=p;
    }
    if(run&&!put(191+run))return false;for(byte b:marker)if(!put(b))return false;*out=i;return true;
}
}
