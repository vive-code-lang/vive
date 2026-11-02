#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <span>
using byte = std::uint8_t;
using word = std::uint64_t;

extern "C" bool cpp_reverse_find(const byte *data, size_t size, word target, word *used) {
    std::span<const byte> input(data,size);
    auto match=std::find_if(input.rbegin(),input.rend(),[target](byte x){return x!=target;});
    *used=input.size()-static_cast<size_t>(match-input.rbegin());
    return true;
}
extern "C" bool cpp_words(const byte *data, size_t size, word target, word *used) {
    if (!size || data[size-1]!=target) {
        *used=size;
        return true;
    }
    --size;
    word repeated=0x0101010101010101ULL*target;
    while (size>=8) {
        word lanes;
        std::memcpy(&lanes,data+size-8,sizeof(lanes));
        if constexpr (std::endian::native==std::endian::big)
            lanes=__builtin_bswap64(lanes);
        lanes^=repeated;
        if (lanes) {
            *used=size-std::countl_zero(lanes)/8;
            return true;
        }
        size-=8;
    }
    while (size && data[size-1]==target) --size;
    *used=size;
    return true;
}
