// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#pragma clang fp contract(off)
using W=std::uint64_t;using B=std::uint8_t;
namespace {
template<class T> T load(const B *src,size_t i){T x;std::memcpy(&x,src+i*sizeof(T),sizeof(T));return x;}
void store(B *dst,size_t i,double x){std::memcpy(dst+8*i,&x,8);}
void welch(const B *src,B *dst,size_t n){
    const size_t half=n/2;const double c=2.0/double(n-1);
    for(size_t lane=0;lane<4;++lane){
        double t=(c+double(3-lane))-double(half);
        for(size_t offset=0;offset<half;offset+=4){
            const size_t left=half-offset-4+lane,right=half+offset+3-lane;
            const double weight=std::fma(-t,t,1.0);
            store(dst,left,load<std::int32_t>(src,left)*weight);
            store(dst,right,load<std::int32_t>(src,right)*weight);
            t+=4.0;
        }
        if(lane==0){
            // The x86 callback revisits its last vector pair in the scalar tail.
            t=((t-4.0)+1.0)-1.0;
            const double weight=std::fma(-t,t,1.0);
            store(dst,0,load<std::int32_t>(src,0)*weight);
            store(dst,n-1,load<std::int32_t>(src,n-1)*weight);
        }
    }
}
}
extern "C" bool cpp_audio_lpc(const B *src,size_t bytes,B *dst,size_t cap,W n,W stage,W *count){
    if((n!=256&&n!=4096)||stage>1||bytes<n*(stage?8:4)||cap<(stage?72:n*8))return false;
    if(stage==0){welch(src,dst,n);*count=n;}
    else{
        for(unsigned lag=0;lag<=8;++lag){
            double sums[2]={1.0,0.0};
            for(size_t i=lag;i<n;++i)sums[i&1]+=load<double>(src,i)*load<double>(src,i-lag);
            store(dst,lag,sums[0]+sums[1]);
        }
        *count=9;
    }
    return true;
}
