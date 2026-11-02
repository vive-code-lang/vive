#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>

#include "record_layout.h"
static_assert(sizeof(xatu_coefficient) == 8);
extern "C" int sort_offsets(const void *, const void *);
extern "C" void rust_record_sort(std::uint8_t *, std::size_t);

extern "C" bool vive_record_compare(const std::uint8_t *a, std::size_t an,
                                    const std::uint8_t *b, std::size_t bn, std::uint64_t *out) {
    if (an != 8 || bn != 8) return false;
    int relation = sort_offsets(a, b);
    *out = relation < 0 ? 0 : relation > 0 ? 2 : 1;
    return true;
}

extern "C" bool controlled_record(std::uint8_t *data, std::size_t len, std::uint64_t first,
                                  std::uint64_t n, std::uint64_t width, std::uint64_t *out) {
    if (width != 8 || first > len || n > (len - first) / width) return false;
    auto *records = reinterpret_cast<xatu_coefficient *>(data + first);
#ifdef LIBC_RECORD
    std::qsort(records, n, width, sort_offsets);
#elif defined(RUST_RECORD)
    rust_record_sort(data + first, n);
#else
    std::sort(records, records + n, [](const auto &a, const auto &b) { return sort_offsets(&a, &b) < 0; });
#endif
    *out = 0;
    return true;
}
