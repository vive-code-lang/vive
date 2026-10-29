#include <unicode/utf8.h>
#include <cstdint>
#include <string>
#include <string_view>

using Word = std::uint64_t;

static bool boundary(std::string_view s, std::size_t at) {
    return at == s.size() || (at < s.size() && !U8_IS_TRAIL(s[at]));
}

extern "C" __attribute__((noinline)) Word range_loop(std::string_view text, Word rounds) {
    Word h = 17;
    for (Word i = 0; i < rounds; ++i) {
        const auto lo = i & 63, mid = (i * 7 + 3) & 63;
        h *= 33;
        if (boundary(text,lo)) {
            auto part = text.substr(lo);
            h = (h + 1) * 33;
            if (boundary(part,mid)) {
                auto left = part.substr(0,mid), right = part.substr(mid);
                h = ((h + 1) * 33 + right.size()) * 33 + left.size();
            }
        }
    }
    return h;
}

extern "C" bool vive_ranges(const std::uint8_t *p, std::size_t n, Word rounds, Word *out) {
    for (std::size_t i = 0; i < n;) {
        UChar32 code;
        U8_NEXT(p,i,n,code);
        if (code < 0) return false;
    }
    std::string_view text(n ? reinterpret_cast<const char*>(p) : "",n);
#ifdef BORROWED_INPUT
    *out = range_loop(text,rounds);
#else
    std::string owned(text);
    *out = range_loop(owned,rounds);
#endif
    return true;
}
