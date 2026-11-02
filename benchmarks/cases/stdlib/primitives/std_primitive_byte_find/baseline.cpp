#include "views.hpp"
#include <cstring>

extern "C" bool cpp_find_byte(const std::uint8_t *src, std::size_t n, std::uint64_t start,
                              std::uint64_t value, std::uint64_t *out) {
    if (!format::admit(format::read(src,n),format::out(out))) return false;
    const void *hit = start < n && value <= 255 ? std::memchr(src+start,value,n-start) : nullptr;
    *out = hit ? static_cast<const std::uint8_t *>(hit)-src : n;
    return true;
}
