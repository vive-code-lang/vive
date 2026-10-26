#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

extern "C" bool split(const uint64_t *__restrict src, size_t source_size,
                      uint64_t *__restrict tags, size_t tag_size,
                      uint64_t *__restrict values, size_t value_size, uint64_t stop) {
    const size_t count = std::min({source_size, tag_size, value_size, size_t(stop)});
    for (size_t i = 0; i < count; ++i) {
        tags[i] = src[i] >> 8;
        values[i] = src[i] & 255;
    }
    if (count < stop && count < source_size && count < tag_size)
        tags[count] = src[count] >> 8;
    return count == stop;
}

extern "C" bool run_split(uint64_t n, uint64_t stop, uint64_t *result) {
    std::vector<uint64_t> src(n), tags(n), values(n);
    for (size_t i = 0; i < n; ++i) src[i] = i * UINT64_C(1315423911);
    uint64_t digest = split(src.data(), n, tags.data(), n, values.data(), n, stop);
    for (size_t i = 0; i < n; ++i) digest = (digest * 33 + tags[i]) * 33 + values[i];
    *result = digest;
    return true;
}
