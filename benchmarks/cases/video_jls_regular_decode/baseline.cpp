// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
extern "C" bool cpp_video_jls_regular_decode(word raw,word count,word bias,word near,word k,word *error){
    int64_t b=int32_t(bias);bool flip=!near&&!k&&b<0&&word(-2*b)>=count;
    int64_t x=int32_t(raw),e=(x&1)?-(x+1)/2:x/2;*error=flip?-e-1:e;return true;
}
