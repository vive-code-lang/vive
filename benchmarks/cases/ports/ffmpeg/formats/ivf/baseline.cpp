#include <cstddef>
#include <cstdint>
#include <cstring>

namespace {
bool overlaps(std::uintptr_t first, std::uintptr_t last,
              std::uintptr_t other_first, std::uintptr_t other_last) {
    return first <= other_last && other_first <= last;
}
}

extern "C" bool cpp_ivf(const std::uint8_t *src, std::size_t length,
                        std::uint64_t *size, std::uint64_t *pts) {
    if (length < 12 || !src || !size || !pts) return false;
    const auto input = reinterpret_cast<std::uintptr_t>(src);
    const auto size_address = reinterpret_cast<std::uintptr_t>(size);
    const auto pts_address = reinterpret_cast<std::uintptr_t>(pts);
    const auto input_last = input + (length - 1);
    const auto size_last = size_address + sizeof(*size) - 1;
    const auto pts_last = pts_address + sizeof(*pts) - 1;
    if (input_last < input || size_last < size_address || pts_last < pts_address ||
        overlaps(input, input_last, size_address, size_last) ||
        overlaps(input, input_last, pts_address, pts_last) ||
        overlaps(size_address, size_last, pts_address, pts_last)) return false;

    std::uint32_t size_field;
    std::uint64_t pts_field;
    std::memcpy(&size_field, src, sizeof(size_field));
    std::memcpy(&pts_field, src + 4, sizeof(pts_field));
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    size_field = __builtin_bswap32(size_field);
    pts_field = __builtin_bswap64(pts_field);
#endif
    *size = size_field;
    *pts = pts_field;
    return true;
}
