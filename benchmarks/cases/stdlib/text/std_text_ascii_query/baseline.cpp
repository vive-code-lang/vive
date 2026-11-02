#include "text.hpp"
#include <algorithm>
extern "C" bool vive_text_ascii_query(const Byte *left, std::size_t n, const Byte *right,
                                      std::size_t m, Word mode, Word *out) {
    if (mode >= UINT64_MAX - 1) return vive_text_elapsed(mode, out);
    std::string a(reinterpret_cast<const char *>(left), n), b(reinterpret_cast<const char *>(right), m);
    text_mark(1);
    *out = mode == 0 ? std::all_of(a.begin(), a.end(), [](Byte x) { return x < 128; }) :
           std::equal(a.begin(), a.end(), b.begin(), b.end(),
                      [](Byte x, Byte y) { return ascii_case(x, false) == ascii_case(y, false); });
    text_mark(2);
    return true;
}
