#include "views.hpp"
using namespace format;
extern "C" bool cpp_format_daud(Byte *p, std::size_t n, Word size, Word *used) {
    if (!admit(write(p,n),out(used)) || n < 2) return false;
    p[0] = size >> 8; p[1] = size;
    if (n < 4) return false;
    p[2] = 0x80; p[3] = 0x10;
    *used = 4;
    return true;
}
