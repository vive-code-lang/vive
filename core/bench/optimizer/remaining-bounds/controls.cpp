#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstring>

static bool valid(std::uintptr_t p, std::size_t n) {
    return n == 0 || (p && n - 1 <= UINTPTR_MAX - p);
}

static bool overlaps(std::uintptr_t a, std::size_t n, std::uintptr_t b, std::size_t m) {
    return n && m && (a <= b ? b - a < n : a - b < m);
}

extern "C" bool vive_entry(const std::uint8_t *src, std::size_t n, std::uint8_t *dst, std::size_t m,
                           std::uint64_t *result) {
    auto a = reinterpret_cast<std::uintptr_t>(src);
    auto b = reinterpret_cast<std::uintptr_t>(dst);
    auto r = reinterpret_cast<std::uintptr_t>(result);
    if (!valid(a, n) || !valid(b, m) || !valid(r, sizeof(*result)) ||
        overlaps(a, n, b, m) || overlaps(a, n, r, sizeof(*result)) || overlaps(b, m, r, sizeof(*result)))
        return false;
    const auto copied = m < n / 8 * 8 ? m / 8 * 8 : std::min(m, n);
    if (copied) std::memcpy(dst, src, copied);
    if (m < n) return false;
    *result = n;
    return true;
}
