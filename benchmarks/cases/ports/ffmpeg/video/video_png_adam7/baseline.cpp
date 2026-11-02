// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstring>
using namespace video;
static int paeth(int a,int b,int c) {
    const int da=std::abs(b-c),db=std::abs(a-c),dc=std::abs(a+b-2*c);
    return da<=db&&da<=dc ? a : db<=dc ? b : c;
}
template<unsigned Filter,size_t Lanes>
static void decode(const byte *__restrict src,byte *__restrict row,size_t n,size_t step) {
    std::array<byte,8> left{},corner{};
    if constexpr(Lanes)step=Lanes;
    for(size_t start=0;start<n;start+=step){
        for(size_t lane=0;lane<std::min(step,n-start);++lane){
            const byte upper=row[start+lane];
            const int prediction=Filter==1?left[lane]:Filter==3?(int(left[lane])+upper)/2:paeth(left[lane],upper,corner[lane]);
            left[lane]=src[start+lane]+prediction;
            corner[lane]=upper;
            row[start+lane]=left[lane];
        }
    }
}
template<unsigned Filter>
static void dispatch(const byte *src,byte *row,size_t n,word bpp){
    if(bpp==4)decode<Filter,4>(src,row,n,4);
    else if(bpp==8)decode<Filter,8>(src,row,n,8);
    else decode<Filter,0>(src,row,n,bpp);
}
extern "C" bool cpp_video_png_adam7(const byte *src,size_t n,byte *row,size_t cap,word kind,word bpp,word *written){
    if(!admitted(read(src,n),write(row,cap),result(written)) || kind>4 || n<bpp || cap<n ||
        !(bpp>=1&&bpp<=4||bpp==6||bpp==8))return false;
    switch(kind){
        case 0:std::memcpy(row,src,n);break;
        case 1:dispatch<1>(src,row,n,bpp);break;
        case 2:for(size_t i=0;i<n;++i)row[i]+=src[i];break;
        case 3:dispatch<3>(src,row,n,bpp);break;
        case 4:dispatch<4>(src,row,n,bpp);break;
    }
    *written=n;
    return true;
}
