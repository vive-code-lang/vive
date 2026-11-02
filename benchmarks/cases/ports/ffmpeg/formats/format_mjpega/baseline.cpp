#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_mjpega(const Byte *src, std::size_t n, Word *action,
        Word *quant, Word *huff, Word *frame, Word *scan, Word *data) {
    if (!admit(read(src,n), out(action), out(quant), out(huff), out(frame), out(scan), out(data))) return false;
    Word a=0, q=0, h=0, f=0, s=0, d=0;
    for (std::size_t pos = 0; n - pos >= 2;) {
        const auto *found = static_cast<const Byte *>(std::memchr(src + pos, 0xff, n - pos - 1));
        if (!found) break;
        const auto i = std::size_t(found - src);
        pos = i + 1;
        switch (src[pos]) {
        case 0xdb: q=i+46; break;
        case 0xc4: h=i+46; break;
        case 0xc0: f=i+46; break;
        case 0xe1: if (n-i >= 12 && !std::memcmp(src+i+8,"mjpg",4)) a=2; break;
        case 0xda:
            a=1; s=i+46; d=s;
            if (n-i >= 3) d+=Word(src[i+2])<<8;
            if (n-i >= 4) d+=src[i+3];
            break;
        }
        if (a) break;
    }
    *action=a; *quant=q; *huff=h; *frame=f; *scan=s; *data=d;
    return true;
}
