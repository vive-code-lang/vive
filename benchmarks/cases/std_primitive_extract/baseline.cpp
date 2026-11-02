#include <cstddef>
#include <cstdint>

using Byte = std::uint8_t;
using Word = std::uint64_t;
template<unsigned Step, unsigned Unit>
static void channel(const Byte *src, Byte *dst, std::size_t count, Word component) {
    for (std::size_t i = 0; i < count; ++i)
        for (unsigned b = 0; b < Unit; ++b)
            dst[i*Unit+b] = src[i*Step+component*Unit+b];
}

extern "C" bool cpp_extract(const Byte *src, std::size_t n, Byte *dst, std::size_t cap,
                            Word count, Word step, Word unit, Word component) {
    if (!step || !unit || component >= step/unit || count > n/step || count > cap/unit) return false;
    if (step == 2 && unit == 1) channel<2,1>(src,dst,count,component);
    else if (step == 3 && unit == 1) channel<3,1>(src,dst,count,component);
    else if (step == 4 && unit == 1) channel<4,1>(src,dst,count,component);
    else if (step == 6 && unit == 2) channel<6,2>(src,dst,count,component);
    else return false;
    return true;
}
