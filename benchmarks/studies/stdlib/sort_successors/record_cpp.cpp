#include <algorithm>
#include <cstddef>
#include <cstdint>
#include "../xatu_collections/record_layout.h"

extern "C" int sort_offsets(const void *, const void *);
extern "C" void cpp_record_sort(std::uint8_t *data, std::size_t count) {
    auto *records = reinterpret_cast<xatu_coefficient *>(data);
    std::sort(records, records + count, [](const auto& a, const auto& b) {
        return sort_offsets(&a, &b) < 0;
    });
}
