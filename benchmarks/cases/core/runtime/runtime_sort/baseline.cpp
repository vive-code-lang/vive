#include <cstddef>
#include <cstdint>
#include <cstdlib>
extern "C" int sort_offsets(const void *, const void *);

extern "C" bool cpp_sort(std::uint8_t *data, std::size_t len, std::uint64_t first,
                         std::uint64_t n, std::uint64_t width, std::uint64_t *out) {
    if (width != 8 || first > len || n > (len - first) / width) return false;
    std::qsort(data + first, n, width, sort_offsets);
    *out = 0;
    return true;
}
