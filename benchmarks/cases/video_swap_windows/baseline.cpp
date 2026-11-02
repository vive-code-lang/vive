// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include "split.cpp"
using namespace video;
extern "C" bool cpp_video_swap_windows(byte *p,size_t n,word width,word *out) {
    return admitted(write(p,n),result(out)) && cpp_swap(p,n,width,out);
}
