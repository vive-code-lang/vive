#include <bit>
#include <cstddef>
#include <cstdint>
#include <span>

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
    uint64_t count = 0;
    while ((pos >> 3) < data.size()) {
        unsigned used = pos & 7;
        uint8_t byte = data[pos >> 3] & (255u >> used);
        unsigned zeros = std::countl_zero(byte) - used;
        if (zeros > maximum - count || zeros > UINT64_MAX - pos)
            return false;
        pos += zeros;
        count += zeros;
        if (byte) {
            if (pos == UINT64_MAX)
                return false;
            *out = count;
            return true;
        }
    }
    return false;
}
