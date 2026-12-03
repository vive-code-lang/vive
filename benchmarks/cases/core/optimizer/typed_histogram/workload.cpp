// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"

namespace bench {
using Row = std::uint64_t[49];
using Kernel = bool (*)(Row *, size_t, const std::uint8_t *, size_t);

Sample exercise(void *symbol, const Settings &s) {
    auto tally = reinterpret_cast<Kernel>(symbol);
    Row rows[4]{};
    std::uint8_t samples[192];
    for (size_t i = 0; i < 192; ++i) {
        const size_t v = (37 * i) % 192;
        samples[i] = (v % 4) * 64 + v / 4;
    }
    require(tally(rows, 4, samples, 192), "valid histogram refused");
    const std::uint8_t bad[] = {0, 48, 1};
    require(!tally(rows, 4, bad, 3), "invalid bin accepted");
    for (unsigned c = 0; c < 4; ++c) {
        require(rows[c][0] == 48 + (c == 0), "channel count");
        for (unsigned b = 0; b < 48; ++b)
            require(rows[c][1+b] == 1 + (c == 0 && b == 0), "bin count");
    }
    size_t n = s.shape == "one" ? 1 : 192;
    return measure(s, [&](std::uint64_t) {
        require(tally(rows, 4, samples, n), "timed histogram refused");
        return rows[0][0];
    });
}
}
