// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
using namespace video;
static constexpr byte taps[6][16]={
    {5,6,7,8,6,7,8,9,7,8,9,10,8,9,10,11},
    {3,4,5,6,2,3,4,5,1,2,3,4,0,1,2,3},
    {20,21,22,23,3,4,5,6,2,20,21,22,1,3,4,5},
    {20,3,2,1,21,4,20,3,22,5,21,4,23,6,22,5},
    {21,22,23,24,5,6,7,8,22,23,24,25,6,7,8,9},
    {21,5,22,6,22,6,23,7,23,7,24,8,24,8,25,9}
};
extern "C" bool cpp_video_intra_spatial(byte *plane,size_t n,word origin,word stride,word depth,word h,
                                          word mode,word right,word kind,word *out){
    if(!admitted(write(plane,n),result(out)))return false;
    if(kind==0){if(h!=4||depth!=8||right>UINT32_MAX||mode<7||mode>12)return false;}
    else if(kind!=1||mode!=3||!(h==8||h==16)||!(depth==8||depth==10))return false;
    const word columns=kind?8:4,unit=depth==8?1:2,width=columns*unit;
    const bool reverse=stride>INT64_MAX,top=kind||mode!=12,left=kind||(mode>=8&&mode<=10)||mode==12;
    const bool corner=kind||(mode>=8&&mode<=10);
    const word pitch=reverse?0-stride:stride;
    if(pitch<width||pitch%unit||n<width||origin>n-width||
       pitch>(reverse?origin:n-width-origin)/(h-1))return false;
    if(top&&pitch>(reverse?n-width-origin:origin))return false;
    if(left&&(origin<unit||(reverse&&pitch>(origin-unit)/(h-1))))return false;
    if(corner&&origin-stride<unit)return false;
    auto get=[&](int x,int y){word i=origin+y*stride+x*unit;return plane[i]+(unit==2?256*plane[i+1]:0);};
    if(!kind){
        int edge[13]={};
        const bool transpose=mode==10||mode==12;
        if(top)for(int k=0;k<4;++k)edge[transpose?3-k:5+k]=get(k,-1);
        if(left)for(int k=0;k<4;++k)edge[transpose?5+k:3-k]=get(-1,k);
        if(corner)edge[4]=get(-1,-1);
        for(int k=0;k<4;++k)edge[9+k]=mode==12?edge[8]:int((right>>(8*k))&255);
        for(int y=0;y<4;++y)for(int x=0;x<4;++x){
            unsigned code=taps[mode-7][4*y+x],at=code&15;
            int value=code&16?(edge[at]+edge[at+1]+1)/2:
                (edge[at]+2*edge[at+1]+edge[std::min(12u,at+2)]+2)/4;
            plane[origin+y*stride+x]=value;
        }
    }else{
        auto slope=[&](int size,bool horizontal){
            int r=size/2,center=r-1,total=0;
            for(int k=1;k<=r;++k){
                int high=horizontal?get(center+k,-1):get(-1,center+k);
                int low=horizontal?get(center-k,-1):get(-1,center-k);
                total+=k*(high-low);
            }
            return r==4?(17*total+16)>>5:(5*total+32)>>6;
        };
        const int dx=slope(8,true),dy=slope(h,false);
        const int base=16*(get(7,-1)+get(-1,h-1)+1)-3*dx-(int(h/2)-1)*dy;
        for(int y=0;y<int(h);++y)for(int x=0;x<8;++x){
            int v=std::clamp((base+x*dx+y*dy)>>5,0,(1<<depth)-1);
            word at=origin+y*stride+x*unit;plane[at]=v;if(unit==2)plane[at+1]=v>>8;
        }
    }
    *out=h*columns;
    return true;
}
