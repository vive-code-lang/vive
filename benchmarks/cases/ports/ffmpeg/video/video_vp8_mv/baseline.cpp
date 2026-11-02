// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "range.hpp"
using namespace video;
extern "C" bool cpp_video_vp8_mv(const byte *src,size_t n,const byte *p,size_t np,word high,word count,word code,word *r,word *v){
    if(!admitted(read(src,n),read(p,np),result(r),result(v))||!vp8::cursor(n,high,count,code)||np<19)return false;
    vp8::Reader reader{src,n,uint32_t(high),uint32_t(count),uint32_t(code)};
    unsigned mv=reader.motion(p);reader.publish(r,v,mv,16);return true;
}
