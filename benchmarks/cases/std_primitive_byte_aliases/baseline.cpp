#include "views.hpp"
#include <string_view>
using Byte = std::uint8_t; using Word = std::uint64_t;

static Word shared(std::string_view left, std::string_view right) {
    return static_cast<Byte>(left[0])*257 + static_cast<Byte>(right[0]) + left.size()+right.size();
}
extern "C" bool cpp_aliases(const Byte *src, std::size_t n, Byte *dst, std::size_t cap, Word *out) {
    if (!format::admit(format::read(src,n),format::write(dst,cap),format::out(out)) || n < 5 || cap < 4) return false;
    std::string_view s(reinterpret_cast<const char *>(src),n);
    auto first = shared(s,s), second = shared(s.substr(0,4),s.substr(1,4));
    dst[0] = dst[2]; *out = first+second+dst[0];
    return true;
}
