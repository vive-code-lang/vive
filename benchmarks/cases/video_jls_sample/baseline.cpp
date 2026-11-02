// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include "job.h"
#include <algorithm>
#include <array>
#include <cstdlib>
using namespace video;
using RGB=std::array<int,3>;
static RGB unpack(const byte *p){return {p[0],p[1],p[2]};}
static int gradient(int delta) {
    const int n=std::abs(delta);
    const int q=(n>0)+(n>=3)+(n>=7)+(n>=21);
    return delta<0?-q:q;
}
static unsigned exponent(word index) {
    return index<16 ? index/4 : index<24 ? 4+(index-16)/2 : index-16;
}
extern "C" bool cpp_video_jls_sample(const byte *last,size_t n,byte *dst,size_t cap,
                                       word job,word edge,word index,word *next) {
    if (!admitted(read(last,n),write(dst,cap),result(next)) || n!=cap || !n || n%3 ||
        index>31 || edge>0xffffff) return false;
    RGB left=unpack(last), diagonal={int(edge&255),int((edge>>8)&255),int(edge>>16)};
    for(size_t i=0;i<n;){
        RGB above=unpack(last+i), right=unpack(last+(i+3<n?i+3:i)), ctx{}, predicted{};
        for(int c=0;c<3;++c){
            ctx[c]=81*gradient(right[c]-above[c])+9*gradient(above[c]-diagonal[c])+gradient(diagonal[c]-left[c]);
            predicted[c]=std::clamp(left[c]+above[c]-diagonal[c],std::min(left[c],above[c]),std::max(left[c],above[c]));
        }
        if(ctx[0]||ctx[1]||ctx[2]){
            for(int c=0;c<3;++c){
                word bias,error;
                if(!ff_vive_jls_regular(job,std::abs(ctx[c]),&bias,&error))return false;
                const int sign=ctx[c]<0?-1:1;
                const int base=std::clamp(predicted[c]+sign*int(bias),0,255);
                predicted[c]=byte(base+sign*int(error));
            }
        }else{
            size_t room=(n-i)/3, run=0;
            while(run<room){
                word bit,tail;
                if(!ff_vive_jls_bits(job,1,&bit))return false;
                const unsigned j=exponent(index);
                if(!bit){
                    if(!ff_vive_jls_bits(job,j,&tail)||tail>room-run)return false;
                    run+=tail; break;
                }
                const size_t step=size_t(1)<<j;
                if(step>room-run){run=room;break;}
                run+=step;index=std::min<word>(31,index+1);
            }
            for(size_t end=i+3*run;i<end;i+=3)std::copy(left.begin(),left.end(),dst+i);
            if(i==n)break;
            above=unpack(last+i);
            for(int c=0;c<3;++c){
                word error;
                if(!ff_vive_jls_interrupt(job,exponent(index),&error))return false;
                predicted[c]=byte(above[c]+(above[c]<left[c]?-1:1)*int(error));
            }
            if(index)--index;
        }
        std::copy(predicted.begin(),predicted.end(),dst+i);
        left=predicted;diagonal=above;i+=3;
    }
    *next=index;
    return true;
}
