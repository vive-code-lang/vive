// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>

namespace bench {
constexpr unsigned rows = 16, rounds = 64;

static uint64_t expected(uint64_t seed, unsigned mask) {
    // A counter plus its fixed weight grows by the peer's current sum.
    std::array<uint64_t, rows> values;
    for (unsigned i = 0; i < rows; ++i) values[i] = seed + i;
    for (unsigned i = 0; i < rows; ++i) {
        unsigned j = i ^ mask;
        if (j < i) continue;
        for (unsigned k = 0; k < rounds; ++k) {
            values[i] += values[j];
            values[j] += values[i];
        }
    }
    uint64_t sum = 0;
    for (unsigned i = 0; i < rows; ++i) sum = 31 * sum + values[i] - (seed + i);
    return sum;
}

Sample exercise(void *symbol, const Settings &s) {
    auto run = reinterpret_cast<bool (*)(uint64_t, uint64_t, uint64_t, uint64_t *)>(symbol);
    uint64_t result = 9;
    require(!run(rows - 1, 1, s.seed, &result) && result == 9, "missing final peer");
    for (unsigned mask : {0u, rows})
        require(!run(rows, mask, s.seed, &result) && result == 9, "invalid peer");
    for (unsigned mask = 1; mask < rows; ++mask)
        require(run(rows, mask, s.seed, &result) && result == expected(s.seed, mask), "row totals");
    return measure(s, [&](uint64_t i) {
        require(run(rows, 1 + i % (rows - 1), s.seed, &result), "timed row updates");
        return result;
    });
}
}
