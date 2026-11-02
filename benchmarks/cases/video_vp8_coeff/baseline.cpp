// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "range.hpp"
using namespace video;
extern "C" bool cpp_video_vp8_coeff(const byte *src,size_t n,const byte *p,size_t np,byte *dst,size_t nd,
                                      word high,word count,word code,word first,word ctx,word dc,word ac,word *r,word *v){
    if(!admitted(read(src,n),read(p,np),write(dst,nd),result(r),result(v))||!vp8::cursor(n,high,count,code)||
       np<528||nd<32||first>1||ctx>2||dc>65535||ac>65535)return false;
    vp8::Reader reader{src,n,uint32_t(high),uint32_t(count),uint32_t(code)};
    unsigned last=reader.tokens(p,dst,first,ctx,dc,ac);reader.publish(r,v,last,5);return true;
}
