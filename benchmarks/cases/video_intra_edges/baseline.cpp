// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
using namespace video;
extern "C" bool cpp_video_intra_edges(byte *p,size_t n,byte *coeff,size_t nc,byte *taps,size_t nt,
                                        word origin,word stride,word side,word mode,word operation,word *out){
    if (!admitted(write(p,n),write(coeff,nc),write(taps,nt),result(out)) ||
        mode>1 || operation>2 || (side!=4 && side!=8)) return false;
    const bool filter=operation!=1, add=operation!=0, reverse=stride>INT64_MAX;
    const word pitch=reverse?0-stride:stride;
    if ((filter && (side!=8 || nt<50)) || (add && nc<2*side*side) ||
        pitch<side || n<side || origin>n-side) return false;
    if(pitch>(reverse?origin:n-side-origin)/(side-1))return false;
    if(mode==0 && pitch>(reverse?n-side-origin:origin))return false;
    if(mode==1 && (!origin || (reverse && pitch>(origin-1)/(side-1))))return false;
    byte edge[8];
    for(word i=0;i<side;++i)edge[i]=mode?p[origin-1+i*stride]:p[origin-stride+i];
    for(word i=0;i<side;++i){
        byte sample=filter?edge[i]:p[mode?origin-1+i*stride:origin-stride+i];
        if(filter){
            sample=(edge[i?i-1:i]+2*sample+edge[std::min(i+1,side-1)]+2)/4;
            const word slot=2*(mode?7-i:9+i);
            taps[slot]=sample;taps[slot+1]=0;
        }
        for(word j=0;j<side;++j){
            const word x=mode?j:i, y=mode?i:j;
            if(add){
                const word k=2*(y*side+x);
                sample+=coeff[k];coeff[k]=0;coeff[k+1]=0;
            }
            p[origin+y*stride+x]=sample;
        }
    }
    *out=side*side;
    return true;
}
