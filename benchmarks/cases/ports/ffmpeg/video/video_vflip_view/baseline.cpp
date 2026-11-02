// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
extern "C" bool cpp_video_vflip_view(word index,word h,word sub,word origin,word stride,word low,word high,
                                      word *flipped,word *pitch){
    if(!admitted(result(flipped),result(pitch))||!h||h>INT32_MAX||origin<low||origin>high)return false;
    word last=h-1;
    if(stride && (index==1||index==2)){if(sub>=64)return false;last>>=sub;}
    const bool negative=stride>INT64_MAX;const word step=negative?0-stride:stride;
    if(step>INT32_MAX||last*step>(negative?origin-low:high-origin))return false;
    *flipped=origin+last*stride;*pitch=0-stride;return true;
}
