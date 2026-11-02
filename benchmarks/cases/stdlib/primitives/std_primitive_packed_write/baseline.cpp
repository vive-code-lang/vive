#include "views.hpp"
#include <algorithm>
#include <vector>

extern "C" bool cpp_roundtrip(const std::uint8_t *s, std::size_t n, std::uint8_t *d, std::size_t cap,
                              std::uint64_t start, std::uint64_t length, std::uint64_t offset, std::uint64_t *out) {
    if (!format::admit(format::read(s,n),format::write(d,cap),format::out(out)) || start > n || length > n-start)
        return false;
    std::vector<std::uint8_t> packed(s+start,s+start+length);
    if (offset > cap || length > cap-offset) return false;
    std::copy(packed.begin(),packed.end(),d+offset); *out = length; return true;
}
