#include <cstdint>
using Word = std::uint64_t;

extern "C" bool cpp_limited(Word n, Word d, Word factor, Word side, Word *out) {
    if (!side && !d) *out = 77;
    else *out = factor < (side ? 9 : n/d);
    return true;
}
extern "C" bool cpp_record(Word n, Word side, Word supplied, Word marker, Word *out) {
    if ((side ? marker : n%36) != 0) return false;
    *out = side ? supplied : n/36;
    return true;
}
extern "C" bool cpp_dead(Word n, Word d, Word mode, Word *out) {
    if (!d) return false;
    *out = mode == 0 ? n/d : mode == 1 ? n%d : 37;
    return true;
}
