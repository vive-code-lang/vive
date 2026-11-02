#include "views.hpp"
using namespace format;
template<class T> static Word le(const Byte *p) {
    Word value=0; for (std::size_t i=0;i<sizeof(T);++i) value|=Word(p[i])<<(8*i); return value;
}
extern "C" bool cpp_format_rf64(const Byte *src,std::size_t n,Word size,Word strict,
        Word *left,Word *data,Word *samples,Word *rows) {
    if (!admit(read(src,n),out(left),out(data),out(samples),out(rows)) || n<24 || size<24) return false;
    const auto riff=le<Word>(src), count=le<Word>(src+16);
    auto bytes=le<Word>(src+8);
    Word remaining=UINT64_MAX,entries=0;
    if (!strict) { if (bytes>INT64_MAX || count>INT64_MAX) return false; }
    else {
        if (n<28 || size<28) return false;
        entries=le<std::uint32_t>(src+24);
        if (28+12*entries>size) return false;
        if (riff==0 || riff==UINT64_MAX) { if (!bytes) bytes=UINT64_MAX; }
        else {
            const auto overhead=size+(size&1)+12;
            if (riff>INT64_MAX || overhead>riff || bytes>riff-overhead) return false;
            remaining=riff-overhead;
        }
    }
    *left=remaining; *data=bytes; *samples=count; *rows=entries; return true;
}
