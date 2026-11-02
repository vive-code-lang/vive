#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_nal(const Byte *src, std::size_t n, Word *result) {
    if (!admit(read(src,n), out(result)) || n > INT32_MAX) return false;
    std::size_t cursor=0, removed=0, consumed=n;
    while (n-cursor >= 3) {
        const auto *z = static_cast<const Byte *>(std::memchr(src+cursor,0,n-cursor-2));
        if (!z) break;
        cursor=std::size_t(z-src);
        if (z[1] == 0) {
            if (z[2] == 1 || (removed && z[2] == 2)) { consumed=cursor; break; }
            if (z[2] == 3) { ++removed; cursor+=3; continue; }
        }
        ++cursor;
    }
    *result=(Word(consumed-removed)<<32) | consumed;
    return true;
}
