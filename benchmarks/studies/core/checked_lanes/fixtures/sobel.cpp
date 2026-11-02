// Fused binary32 FFmpeg Sobel byte row, with the same prepared row ABI.
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstddef>
#include <cstdint>

static uint8_t clip(float adjusted, bool unsigned_lane) {
    const uint32_t bits = std::bit_cast<uint32_t>(adjusted);
    if (bits >= 0x80000000u)
        return bits >= 0xbf800000u && unsigned_lane ? 255 : 0;
    if (bits >= 0x4f000000u)
        return unsigned_lane ? 255 : 0;
    return static_cast<uint8_t>(std::min(static_cast<uint32_t>(adjusted), 255u));
}

extern "C" bool vive_sobel_icl_fma(const uint8_t *top, size_t nt, const uint8_t *mid, size_t nm,
                                    const uint8_t *bottom, size_t nb, uint8_t *dst, size_t nd,
                                    uint64_t left, uint64_t center, uint64_t right,
                                    uint64_t scale_bits, uint64_t bias_bits) {
    const size_t outer = std::max({left, center, right});
    const size_t inner = std::max(left, right);
    const size_t n = std::min({nd, nt > outer ? nt-outer : 0, nb > outer ? nb-outer : 0,
                              nm > inner ? nm-inner : 0});
    const float scale = std::bit_cast<float>(static_cast<uint32_t>(scale_bits));
    const float bias = std::bit_cast<float>(static_cast<uint32_t>(bias_bits));
    for (size_t i=0; i<n; ++i) {
        const int diagonal = int(bottom[i+right])-int(top[i+left]);
        const float x = std::abs(2*(int(bottom[i+center])-int(top[i+center])) + diagonal
                                 + int(bottom[i+left])-int(top[i+right]));
        const float y = std::abs(2*(int(mid[i+right])-int(mid[i+left])) + diagonal
                                 - int(bottom[i+left])+int(top[i+right]));
        const float magnitude = std::sqrt(std::fma(y, y, x*x));
        dst[i] = clip(std::fma(magnitude, scale, bias), i < (nd & ~size_t(15)));
    }
    return n == nd;
}
