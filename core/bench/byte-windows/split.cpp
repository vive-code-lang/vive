#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <span>

extern "C" bool cpp_swap(std::uint8_t *data, std::size_t size, std::uint64_t width,
                         std::uint64_t *exchanged) {
    if (width > size / 2) return false;
    if (width) {
        auto bytes = std::span(data, size);
        auto left = bytes.first(width);
        std::swap_ranges(left.begin(), left.end(), bytes.subspan(width, width).begin());
    }
    *exchanged = width;
    return true;
}
