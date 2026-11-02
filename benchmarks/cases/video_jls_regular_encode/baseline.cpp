// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
extern "C" bool cpp_video_jls_regular_encode(word residual,word range,word count,word bias,word near,word k,word *error,word *code){
    int64_t b=int32_t(bias);bool flip=!near&&!k&&b<0&&word(-2*b)>=count;
    if(!admitted(result(error),result(code))||!range||range>65536)return false;
    int64_t e=int32_t(residual);if(e<0)e+=int64_t(range);if(e<0||word(e)>=range)return false;
    if(word(e)>=(range+1)/2)e-=int64_t(range);
    *error=e;*code=e<0?-2*e-1-flip:2*e+flip;return true;
}
