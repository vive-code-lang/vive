// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
using namespace video;
extern "C" bool cpp_video_jpeg_restart(const byte *p,size_t n,word *used,word *interval,word *valid){
    if(!admitted(read(p,n),result(used),result(interval),result(valid)))return false;
    bool ok=n>=4&&p[0]==0&&p[1]==4;*used=ok?4:n<2?n:2;*interval=ok?(256*p[2]+p[3]):0;*valid=ok;return true;
}
