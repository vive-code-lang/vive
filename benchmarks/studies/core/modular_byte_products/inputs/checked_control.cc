#include <algorithm>
#include <cstddef>
#include <cstdint>

extern "C" bool vive_checked(const std::uint8_t *a, std::size_t an, const std::uint8_t *b, std::size_t bn,
                             std::uint8_t *out, std::size_t dn, std::size_t n) {
    const auto d = reinterpret_cast<std::uintptr_t>(out);
    auto overlaps = [d,dn](const std::uint8_t *src, std::size_t size) {
        const auto p = reinterpret_cast<std::uintptr_t>(src);
        return size && dn && p < d + dn && d < p + size;
    };
    if (overlaps(a,an) || overlaps(b,bn)) return false;
    const auto end = std::min({n,an,bn,dn});
    for (std::size_t i=0; i<end; ++i) {
        unsigned v = a[i]*b[i];
        if (v > 255) return false;
        out[i] = static_cast<std::uint8_t>(v);
    }
    return n == end;
}
