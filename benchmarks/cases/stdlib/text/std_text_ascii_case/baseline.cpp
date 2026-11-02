#include "text.hpp"
#include <algorithm>
extern "C" bool vive_text_ascii_case(const Byte *raw, std::size_t n, Word mode, Word *out) {
    if (mode >= UINT64_MAX - 1) return vive_text_elapsed(mode, out);
    std::string text(reinterpret_cast<const char *>(raw), n);
    std::string copy;
    const bool upper = mode % 2;
    text_mark(1);
    if (mode >= 2) copy = text;
    std::string &result = mode < 2 ? text : copy;
    std::transform(result.begin(), result.end(), result.begin(),
                   [upper](unsigned char c) { return ascii_case(c, upper); });
    text_mark(2);
    *out = text_digest(result);
    return true;
}
