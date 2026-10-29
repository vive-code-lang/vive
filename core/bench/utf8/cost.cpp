#include <unicode/utf8.h>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>

using Word=std::uint64_t;
static Word scan(const std::uint8_t* input,std::size_t n) {
    std::size_t pos=0;
    while(pos<n) {
        std::size_t start=pos;
        UChar32 c;
        U8_NEXT(input,pos,n,c);
        if(c<0) {
            std::size_t width=U8_IS_LEAD(input[start]) ? 1+U8_COUNT_TRAIL_BYTES(input[start]) : 0;
            std::size_t bad=pos==n && width>pos-start ? 0 : pos-start;
            return (start<<3)+bad+1;
        }
    }
    return n<<3;
}
extern "C" __attribute__((noinline)) bool vive_scan(const std::uint8_t* p,std::size_t n,Word* result) {
    *result=scan(p,n);return true;
}
extern "C" __attribute__((noinline)) bool vive_owned(const std::uint8_t* p,std::size_t n,std::uint8_t* dst,
        std::size_t cap,Word index,Word offset,Word* result) {
    if(scan(p,n)&7)return false;
    const std::string owned(n?reinterpret_cast<const char*>(p):"",n);
    if(offset>cap || n>cap-offset)return false;
    bool boundary=index==n || (index<n && !U8_IS_TRAIL(static_cast<std::uint8_t>(owned[index])));
    if(n)std::memcpy(dst+offset,owned.data(),n);
    *result=4*owned.size()+2*owned.empty()+boundary;
    return true;
}
