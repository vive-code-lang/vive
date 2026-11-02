// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"

#include <array>
#include <cstddef>
#include <cstdint>

namespace bench {
using Word = std::uint64_t;
using Map = bool (*)(std::size_t, Word *);

static Word expected_digest() {
    constexpr Word stride = UINT64_C(11400714819323198485);
    std::array<Word, 32> values;
    for (std::size_t i = 0; i < values.size(); ++i) values[i] = i * stride + 11;
    Word digest = 0, state = 0;
    for (std::size_t i = 0; i < values.size(); ++i) {
        state = (state * 5 + 1) & 31;
        digest = digest * 33 + values[state];
        values[state] ^= 255;
    }
    for (Word value : values) digest = digest * 33 + value;
    return digest;
}

Sample exercise(void *symbol, const Settings &settings) {
    auto map = reinterpret_cast<Map>(symbol);
    auto lifecycle = [&](Word) {
        Word digest;
        require(map(32, &digest), "32-key map refused");
        return digest;
    };
    require(lifecycle(0) == expected_digest(), "map hit/update/erase digest differs");
    return measure(settings, lifecycle);
}
}
