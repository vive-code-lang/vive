// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
extern "C" bool cpp_video_jls_golomb(word count,word sum,word run,word *k) {
    if (!count || count > INT32_MAX || sum > INT32_MAX || run > 1) return false;
    const word target=sum+(run ? count/2 : 0);
    if (target > INT32_MAX) return false;
    if (target <= count) {*k=0;return true;}
    const unsigned shift=__builtin_clzll(count)-__builtin_clzll(target);
    *k=shift+((count<<shift)<target);
    return true;
}
