// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"
#include <bit>

namespace bench {
Sample exercise(void *symbol, const Settings &s) {
    using opt::Word;
    auto fn = reinterpret_cast<bool (*)(const uint8_t *, size_t, Word, Word *)>(symbol);
    const size_t n = 4 * std::stoul(std::string(s.shape));
    auto data = opt::bytes(n + 4, s.seed);
    auto p = data.data() + 1;
    auto fold = [&](size_t bytes, bool low) {
        Word out;
        require(fn(p, bytes, low, &out), "numeric reduction refused");
        return out;
    };
    constexpr uint32_t nan = 0x7fc00000u;
    for (bool low : {false, true}) {
        uint32_t best = nan;
        for (size_t i = 0; i < n; i += 4) {
            uint32_t x = 0;
            for (size_t j = 0; j < 4; ++j) x |= uint32_t(p[i+j]) << (8*j);
            if ((x & 0x7fffffffu) > 0x7f800000u) continue;
            float a = std::bit_cast<float>(x), b = std::bit_cast<float>(best);
            if (best == nan || (low ? a < b : a > b) || (a == b && (low ? x > best : x < best)))
                best = x;
        }
        require(fold(n + 3, low) == best, "unaligned reduction with trailing bytes");
    }
    // Signaling NaN, negative zero and positive zero in little-endian order.
    uint8_t edge[] = {1,0,128,127, 0,0,0,128, 0,0,0,0};
    Word out;
    require(fn(edge, 4, 1, &out) && out == nan, "all NaNs");
    require(fn(edge, 12, 1, &out) && out == 0x80000000u, "minimum zero");
    require(fn(edge, 12, 0, &out) && out == 0, "maximum zero");
    return measure(s, [&](Word i) { return fold(n + 3, i & 1); });
}
}
