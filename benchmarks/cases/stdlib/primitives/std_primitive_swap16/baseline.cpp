#include <cstdint>
#include <cstddef>

extern "C" bool cpp_swap16(const std::uint8_t *src, std::size_t n, std::uint8_t *dst,
                           std::size_t cap, std::uint64_t *out) {
    if (n%2 || cap < n) return false;
    for (std::size_t i = 0; i < n; i += 2) {
        dst[i] = src[i+1];
        dst[i+1] = src[i];
    }
    *out = n;
    return true;
}
