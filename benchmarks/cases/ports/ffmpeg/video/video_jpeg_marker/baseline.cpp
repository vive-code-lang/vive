// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>
using namespace video;
extern "C" bool cpp_video_jpeg_marker(const byte *p,size_t n,word *used,word *marker){
    if(!admitted(read(p,n),result(used),result(marker)))return false;
    size_t pos=0;
    while(pos<n){
        const auto *hit=static_cast<const byte*>(std::memchr(p+pos,255,n-pos));if(!hit)break;
        pos=hit-p+1;while(pos<n&&p[pos]==255)++pos;if(pos==n)break;
        byte tag=p[pos++];if(tag>=192&&tag<=254){*used=pos;*marker=tag;return true;}
    }
    *used=n;*marker=0;return true;
}
