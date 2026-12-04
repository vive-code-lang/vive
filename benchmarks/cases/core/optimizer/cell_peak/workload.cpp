// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"
#include <algorithm>

namespace bench {
Sample exercise(void *symbol, const Settings &s) {
    using opt::Word;
    auto fn = reinterpret_cast<bool (*)(const uint8_t *, size_t, Word, Word, Word *)>(symbol);
    auto n = 4 * std::stoul(std::string(s.shape));
    auto data = opt::bytes(n + 7, s.seed);
    Word numerator = s.seed | (Word(1) << 63);
    for (size_t i = 0; i < 4; ++i) {
        Word peak = 0;
        for (size_t j = i; j < n + i; j += 4) {
            Word x = 0;
            for (size_t k = 0; k < 4; ++k) x |= Word(data[j+k]) << (8*k);
            peak = std::max(peak, x);
        }
        Word out;
        require(fn(data.data() + i, n + i, numerator, 7, &out) &&
                out == (peak ^ (numerator / 7)), "unaligned cell maximum");
    }
    Word out = 91;
    require(!fn(data.data(), n, numerator, 0, &out) && out == 91, "zero divisor published");
    return measure(s, [&](Word i) {
        require(fn(data.data() + (i & 3), n, numerator + i, 7, &out), "valid row refused");
        return out;
    });
}
}
