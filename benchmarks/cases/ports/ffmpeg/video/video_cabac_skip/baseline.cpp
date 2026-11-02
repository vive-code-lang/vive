// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "cabac.hpp"
using namespace video;
extern "C" bool cpp_video_cabac_skip(const byte *src,size_t n,const byte *table,size_t nt,byte *states,size_t ns,
                                      word low,word range,word pos,word index,word *out){
    if(!admitted(read(src,n),read(table,nt),write(states,ns),result(out))||n<4||pos>n||nt<1280||ns<1024||
       index>=1024||low>UINT32_MAX||range<256||range>510)return false;
    cabac::Reader reader{src,n,table,states,uint32_t(low),uint32_t(range),pos};
    int skip;bool end=false;
    if(!reader.regular(index,skip)||(skip&&!reader.terminate(end)))return false;
    const word advance=reader.pos-pos;
    if(advance>4)return false;
    *out=reader.low|(word(reader.range)<<32)|(advance<<42)|(word(skip?(end?2:1):0)<<45);
    return true;
}
