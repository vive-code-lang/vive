#include <cstdint>

using Word = std::uint64_t;
using Wide = unsigned __int128;

static bool locate(Word origin, Word capacity, Word stride, Word y, Word x,
                   Word width, Word *out) {
    if (origin > capacity || width > capacity) return false;
    const bool negative_stride = stride >> 63;
    const bool negative_y = y >> 63;
    const bool reverse = negative_stride != negative_y;
    const Wide travel = Wide(negative_stride ? Word(0) - stride : stride)
                        * (negative_y ? Word(0) - y : y);
    const Wide start = Wide(origin) + x;
    if (reverse && travel > start) return false;
    const Wide offset = reverse ? start - travel : start + travel;
    if (offset > capacity - width) return false;
    *out = static_cast<Word>(offset);
    return true;
}

extern "C" bool vive_byte_row_offset(Word origin, Word capacity, Word stride,
                                     Word y, Word x, Word width, Word *out) {
    return locate(origin, capacity, stride, y, x, width, out);
}

extern "C" bool vive_smacker_full_offset(Word origin, Word capacity, Word stride,
                                         Word y, Word x, Word *out) {
    if (stride + UINT64_C(0x80000000) > UINT32_MAX || y > INT32_MAX || x > INT32_MAX)
        return false;
    return locate(origin, capacity, stride, y, x, 4, out);
}
