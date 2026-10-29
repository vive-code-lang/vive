#include <unicode/utf8.h>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>

using Word=std::uint64_t;

static bool emit(std::uint8_t *out, std::size_t cap, std::size_t count, Word index, Word value) {
    if (cap/16<=count) return false;
    std::memcpy(out+16*count,&index,8);
    std::memcpy(out+16*count+8,&value,8);
    return true;
}
static bool reverse(Word style, Word count) { return style<2 ? style==1 : (style+count)&1; }

extern "C" __attribute__((noinline)) Word char_stream(std::string_view s,std::uint8_t *out,
        std::size_t cap,Word style,Word family) {
    std::size_t first=0,stop=s.size(),count=0;
    auto p=reinterpret_cast<const std::uint8_t*>(s.data());
    while(first<stop) {
        std::size_t index;
        UChar32 value;
        if(reverse(style,count)) {
            U8_PREV_UNSAFE(p,stop,value);
            index=stop;
        } else {
            index=first;
            U8_NEXT_UNSAFE(p,first,value);
        }
        if(!emit(out,cap,count,family==0 ? index : UINT64_MAX,value)) return UINT64_MAX;
        ++count;
    }
    return count;
}

extern "C" __attribute__((noinline)) Word byte_stream(std::string_view s,std::uint8_t *out,
        std::size_t cap,Word style) {
    std::size_t first=0,stop=s.size(),count=0;
    while(first<stop) {
        std::size_t at=reverse(style,count) ? --stop : first++;
        if(!emit(out,cap,count,UINT64_MAX,static_cast<std::uint8_t>(s[at]))) return UINT64_MAX;
        ++count;
    }
    return count;
}

extern "C" bool vive_iterate(const std::uint8_t *p,std::size_t n,std::uint8_t *dst,std::size_t cap,
                            std::size_t lo,std::size_t hi,Word style,Word family,Word *out) {
    for(std::size_t i=0;i<n;) {
        UChar32 code;U8_NEXT(p,i,n,code);
        if(code<0)return false;
    }
    std::string text(n ? reinterpret_cast<const char*>(p) : "",n);
    if(lo>hi || hi>n || (lo<n && U8_IS_TRAIL(text[lo])) || (hi<n && U8_IS_TRAIL(text[hi])))return false;
    auto part=std::string_view(text).substr(lo,hi-lo);
    Word count=family==2 ? byte_stream(part,dst,cap,style) : char_stream(part,dst,cap,style,family);
    if(count==UINT64_MAX)return false;
    *out=count;
    return true;
}
