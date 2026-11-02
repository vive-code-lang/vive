// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "range.hpp"
using namespace video;
extern "C" bool cpp_video_vp8_modes(const byte *src,size_t n,byte *dst,size_t nd,byte *top,size_t nt,byte *left,size_t nl,
                                      word high,word count,word code,word key,word *r,word *v){
    if(!admitted(read(src,n),write(dst,nd),write(top,nt),write(left,nl),result(r),result(v))||
       !vp8::cursor(n,high,count,code)||key>1||nd<16||nt<4||nl<4)return false;
    vp8::Reader reader{src,n,uint32_t(high),uint32_t(count),uint32_t(code)};
    if(!reader.modes(dst,top,left,key))return false;
    reader.publish(r,v,0,0);return true;
}
