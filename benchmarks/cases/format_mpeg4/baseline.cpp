#include "views.hpp"
#include <algorithm>
using namespace format;

extern "C" bool cpp_format_mpeg4(const Byte *src, std::size_t n, Word *marker,
                                 Word *count, Word *second) {
    if (!admit(read(src, n), out(marker), out(count), out(second))) return false;
    Word packed = n, vops = 0, next_vop = n;
    for (std::size_t i = 0; n - i >= 4;) {
        auto *candidate = static_cast<const Byte *>(std::memchr(src + i + 2, 1, n - i - 3));
        if (!candidate) break;
        auto start = std::size_t(candidate - src - 2);
        if (src[start] || src[start + 1]) { i = start + 1; continue; }
        i = start + 4;
        if (src[start + 3] == 0xb6 && ++vops == 2) next_vop = start;
        if (src[start + 3] == 0xb2) {
            const auto stop = std::min(i + 255, n - 1);
            for (auto at = i; at < stop; ++at)
                if (src[at] == 'p' && !src[at + 1]) { packed = at; break; }
        }
    }
    *marker = packed; *count = vops; *second = next_vop;
    return true;
}
