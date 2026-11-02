#include "ranges.hpp"
using namespace video;
extern "C" bool cpp_video_nal_bits(const byte *src,size_t n,word minimum,word skip,word *out){
    if(!admitted(read(src,n),result(out)))return false;
    auto size=n;if(skip)while(size && !src[size-1])--size;
    word tail=0;if(size && size<=minimum){if(minimum>n)return false;size=minimum;}
    else if(size && src[size-1])tail=1+__builtin_ctz(unsigned(src[size-1]));
    if(size>0xfffffff)return false;*out=8*size-tail;return true;
}
