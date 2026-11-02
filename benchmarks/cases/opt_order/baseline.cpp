#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>

static bool valid(std::uintptr_t ptr, std::size_t len) {
    return !len || (ptr && len - 1 <= UINTPTR_MAX - ptr);
}

static bool overlaps(std::uintptr_t a, std::size_t n, std::uintptr_t b, std::size_t m) {
    return n && m && (a <= b ? b - a < n : a - b < m);
}

static int prefix_compare(const std::uint8_t *a, const std::uint8_t *b, std::size_t n) {
    if constexpr (std::endian::native == std::endian::little || std::endian::native == std::endian::big) {
        if (n >= 8) {
            std::uint64_t x, y;
            std::memcpy(&x, a, 8);
            std::memcpy(&y, b, 8);
            if (x != y) {
                if constexpr (std::endian::native == std::endian::little) {
                    x = __builtin_bswap64(x);
                    y = __builtin_bswap64(y);
                }
                return (x > y) - (x < y);
            }
            return n == 8 ? 0 : std::memcmp(a + 8, b + 8, n - 8);
        }
    }
    if (!n) return 0;
    const int first = a[0] - b[0];
    return first || n == 1 ? first : std::memcmp(a + 1, b + 1, n - 1);
}

extern "C" bool vive_entry(const std::uint8_t *left, std::size_t n, const std::uint8_t *right,
                           std::size_t m, std::uint64_t *result) {
    const auto a = reinterpret_cast<std::uintptr_t>(left);
    const auto b = reinterpret_cast<std::uintptr_t>(right);
    const auto out = reinterpret_cast<std::uintptr_t>(result);
    if (!valid(out, 8) || !valid(a, n) || !valid(b, m) ||
        overlaps(a, n, out, 8) || overlaps(b, m, out, 8)) return false;
    const auto common = std::min(n, m);
    const int different = prefix_compare(left, right, common);
    const int sign = different ? different : (n > m) - (n < m);
    *result = (sign >= 0) + (sign > 0);
    return true;
}
