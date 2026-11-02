// SPDX-License-Identifier: LGPL-2.1-or-later
#include <cstdint>
#include <cstring>
using W=std::uint64_t;
extern "C" bool samples(const std::uint8_t *src,W n,std::uint8_t *dst,W bytes,W op,W a,W b,W c,W value,W *out) {
    if(op==0) { if(n>bytes)return false;std::memcpy(dst,src,n);*out=n;return true; }
    if(op==1) {
        if(a>bytes||c>bytes-a||b>bytes||c>bytes-b)return false;
        std::memmove(dst+b,dst+a,c);*out=c;return true;
    }
    if(op!=2||c>b||(b && a>bytes/b))return false;
    for(W i=0;i<a && b;++i)std::memset(dst+i*b,static_cast<int>(value),c);
    *out=a*c;return true;
}
