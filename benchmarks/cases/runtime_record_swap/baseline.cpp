#include <algorithm>
#include <cstdint>

extern "C" bool cpp_runtime_record_swap(std::uint8_t *data, std::size_t len, std::uint64_t first,
        std::uint64_t count, std::uint64_t width, std::uint64_t i, std::uint64_t j,
        std::uint64_t field, std::uint64_t *out) {
    if (!width || first > len || count > (len - first) / width || i >= count || j >= count) return false;
    auto *row = data + first + i * width;
    if (i != j) std::swap_ranges(row, row + width, data + first + j * width);
    if (field > width || width - field < 4) return false;
    *out = row[field] | (std::uint32_t{row[field + 1]} << 8) |
           (std::uint32_t{row[field + 2]} << 16) | (std::uint32_t{row[field + 3]} << 24);
    return true;
}
