#include <bit>
#include <cstddef>
#include <cstdint>
#include <span>
#include <cstring>
#include <algorithm>

static bool valid(uintptr_t p, size_t n) {
    return n == 0 || (p != 0 && n - 1 <= UINTPTR_MAX - p);
}

extern "C" bool vive_entry(const uint8_t *p, size_t n, uint64_t pos, uint64_t maximum, uint64_t *out) {
    auto src = reinterpret_cast<uintptr_t>(p);
    auto dst = reinterpret_cast<uintptr_t>(out);
    if (!valid(src, n) || !valid(dst, sizeof(*out)) || n == 0)
        return false;
    if (src <= dst ? dst - src < n : src - dst < sizeof(*out))
        return false;

    std::span<const uint8_t> data(p, n);
    const size_t first = pos >> 3;
    if (pos == UINT64_MAX || first >= data.size())
        return false;
    const uint64_t last = pos + std::min(maximum, UINT64_MAX - 1 - pos);
    const size_t end = std::min<size_t>(last >> 3, n - 1);
    auto found = [=](size_t i, unsigned zeros) {
        uint64_t bit = i * uint64_t{8} + zeros;
        if (bit > last)
            return false;
        *out = bit - pos;
        return true;
    };
    uint8_t head = data[first] & (255u >> (pos & 7));
    if (head)
        return found(first, std::countl_zero(head));
    size_t i = first + 1;
    while (i + 8 <= end + 1) {
        uint64_t block;
        std::memcpy(&block, data.data() + i, sizeof block);
        if constexpr (std::endian::native == std::endian::little)
            block = __builtin_bswap64(block);
        if (block)
            return found(i, std::countl_zero(block));
        i += 8;
    }
    for (; i <= end; ++i)
        if (data[i])
            return found(i, std::countl_zero(data[i]));
    return false;
}
