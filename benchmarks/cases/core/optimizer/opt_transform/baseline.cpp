#include <algorithm>
#include <cstddef>
#include <cstdint>

extern "C" bool transform(std::uint64_t *__restrict dst, std::size_t d,
                          const std::uint64_t *__restrict src, std::size_t s,
                          std::uint64_t request, std::uint64_t *out) {
    const auto stop = std::min<std::uint64_t>({request, d, s});
    for (std::size_t i = 0; i < stop; ++i) dst[i] = 3 * src[i] + 7;
    auto last = stop ? dst[stop - 1] : 0;
    std::uint64_t reason = 0;
    if (stop < request) {
        reason = stop == s ? 1 : 2;
        if (reason == 2) last = 3 * src[stop] + 7;
    }
    out[0] = stop;
    out[1] = reason;
    out[2] = last;
    return reason == 0;
}
