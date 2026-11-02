// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <vector>

namespace opt {
using Word = std::uint64_t;

inline Word next(Word &state) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * UINT64_C(2685821657736338717);
}

inline std::vector<Word> words(std::size_t count, Word seed) {
    std::vector<Word> data(count);
    seed |= 1;
    for (Word &value : data) value = next(seed);
    return data;
}

inline std::vector<std::uint8_t> bytes(std::size_t count, Word seed) {
    std::vector<std::uint8_t> data(count);
    seed |= 1;
    for (auto &value : data) value = static_cast<std::uint8_t>(next(seed));
    return data;
}
} // namespace opt
