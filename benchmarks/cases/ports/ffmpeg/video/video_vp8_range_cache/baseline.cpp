// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "range-control.hpp"
using namespace video;
extern "C" bool cpp_video_vp8_range_cache(const byte *src,size_t n,const byte *p,size_t np,byte *dst,size_t nd,word *next){
    return trace_control(src,n,p,np,dst,nd,next);
}
