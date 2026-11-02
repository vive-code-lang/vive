#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_jfif(const Byte *src,std::size_t n,const Byte *header,std::size_t h,
                                Byte *dst,std::size_t capacity,Word skip) {
    if (!admit(read(src,n),read(header,h),write(dst,capacity)) || h<440 || capacity<440) return false;
    std::memcpy(dst,header,440);
    if (skip>n || n-skip>capacity-440) return false;
    if (skip<n) std::memcpy(dst+440,src+skip,n-skip);
    return true;
}
