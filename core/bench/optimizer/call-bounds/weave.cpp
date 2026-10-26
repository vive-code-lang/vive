#include <algorithm>
#include <cstdint>
#include <numeric>
#include <vector>

extern "C" bool vive_weave(uint64_t n, uint64_t first, uint64_t left_width,
                           uint64_t right_width, uint64_t, uint64_t *result) {
    std::vector<uint64_t> src(n), dst(n);
    std::iota(src.begin(), src.end(), uint64_t{17});
    uint64_t middle = first;
    if (first < n) {
        middle += std::min(left_width, n - first);
        uint64_t stop = middle + std::min(right_width, n - middle);
        uint64_t pairs = std::min(middle - first, stop - middle);
        auto out = dst.begin() + first;
        for (uint64_t i = 0; i < pairs; ++i) {
            *out++ = src[first + i];
            *out++ = src[middle + i];
        }
        out = std::copy(src.begin() + first + pairs, src.begin() + middle, out);
        std::copy(src.begin() + middle + pairs, src.begin() + stop, out);
    }
    uint64_t digest = 33 + middle;
    for (auto x : dst) digest = 33 * digest + x;
    *result = digest;
    return true;
}
