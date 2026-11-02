#include "views.hpp"
#include <algorithm>
#include <cstring>

extern "C" bool cpp_prefix(const std::uint8_t *s, std::size_t n, std::uint64_t at, const std::uint8_t *p,
                           std::size_t m, std::uint64_t fold, std::uint64_t *out) {
    if (!format::admit(format::read(s,n),format::read(p,m),format::out(out))) return false;
    if (!m) *out = 1;
    else if (at > n || m > n-at) *out = 0;
    else if (!fold) *out = std::memcmp(s+at,p,m) == 0;
    else *out = std::equal(p,p+m,s+at,[](unsigned a,unsigned b) {
        return a == b || ((a^b) == 32 && (a&0xdf) >= 'A' && (a&0xdf) <= 'Z');
    });
    return true;
}
