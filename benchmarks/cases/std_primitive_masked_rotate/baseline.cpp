#include "views.hpp"
using Word = std::uint64_t;

extern "C" bool cpp_rotate(Word x, Word n, Word far, Word mode, Word *a, Word *count, Word *b,
                           Word *merged, Word *result) {
    if (!format::admit(format::out(a),format::out(count),format::out(b),format::out(merged),format::out(result))) return false;
    Word source = far ? x : x&UINT32_MAX, amount = far ? 33+(n&15) : n&31;
    *a = mode ? source : source<<(amount&63);
    *count = 32-amount; *b = source>>(*count&63); *merged = *a|*b; *result = *merged&UINT32_MAX;
    return true;
}
