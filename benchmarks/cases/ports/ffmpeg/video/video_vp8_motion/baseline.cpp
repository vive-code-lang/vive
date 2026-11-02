// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;
static constexpr int taps[8][6]={
    {0,0,128,0,0,0},{0,-6,123,12,-1,0},{2,-11,108,36,-8,1},{0,-9,93,50,-6,0},
    {3,-16,77,77,-16,3},{0,-6,50,93,-9,0},{1,-8,36,108,-11,2},{0,-1,12,123,-6,0}
};
static void pass(const byte *src,int ss,byte *dst,int ds,int width,int rows,int step,int phase,bool linear){
    for(int y=0;y<rows;++y){
        if(!phase)std::memcpy(dst,src,width);
        else if(linear)for(int x=0;x<width;++x)dst[x]=((8-phase)*src[x]+phase*src[x+step]+4)>>3;
        else{
            const int *f=taps[phase],begin=phase&1?1:0,end=phase&1?5:6;
            for(int x=0;x<width;++x){
                int total=64;for(int k=begin;k<end;++k)total+=f[k]*src[x+(k-2)*step];
                dst[x]=std::clamp(total>>7,0,255);
            }
        }
        if(y+1<rows){src+=ss;dst+=ds;}
    }
}
extern "C" bool cpp_video_vp8_motion(const byte *src,size_t ns,byte *tmp,size_t nt,byte *dst,size_t nd,
                                       word side,word fx,word fy,word linear,word layout,word *count){
    if(!admitted(read(src,ns),write(tmp,nt),write(dst,nd),result(count))||!(side==4||side==8||side==16)||
       layout>3||fx>7||fy>7||linear>1||ns<1536||nt<(side+5)*side||nd<side*side)return false;
    int w=side,ss=layout&1?-64:64,ds=layout&2?-w:w;
    src+=ss>0?260:1220;dst+=ds>0?0:w*(w-1);
    if(!fy)pass(src,ss,dst,ds,w,w,1,fx,linear);
    else if(!fx)pass(src,ss,dst,ds,w,w,ss,fy,linear);
    else{
        int up=linear?0:2-(fy&1),down=linear?1:up+1;
        pass(src-up*ss,ss,tmp,w,w,w+up+down,1,fx,linear);
        pass(tmp+up*w,w,dst,ds,w,w,w,fy,linear);
    }
    *count=side*side;
    return true;
}
