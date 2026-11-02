// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"

namespace bench {
using opt::Word;
using Equal = bool (*)(const std::uint8_t *, std::size_t, const std::uint8_t *, std::size_t, Word *);

Sample exercise(void *symbol, const Settings &settings) {
    auto compare = reinterpret_cast<Equal>(symbol);
    constexpr std::size_t width = 128, rows = 32;
    auto left = opt::bytes(width * rows, settings.seed), right = left;
    if (settings.shape != "equal") {
        auto position = settings.shape == "first" ? 0 : width - 1;
        for (std::size_t row = 0; row < rows; ++row) right[row * width + position] ^= 1;
    }
    auto compare_row = [&](Word i) {
        auto offset = (i % rows) * width;
        Word equal;
        require(compare(left.data() + offset, width, right.data() + offset, width, &equal), "row refused");
        return equal;
    };
    for (Word i = 0; i < rows; ++i) require(compare_row(i) == (settings.shape == "equal"), "wrong row equality");
    Word result;
    require(compare(nullptr, 0, nullptr, 0, &result) && result == 1, "empty slices differ");
    require(compare(left.data(), 1, left.data(), 2, &result) && result == 0, "different lengths compare equal");
    require(compare(left.data(), width, left.data(), width, &result) && result == 1, "aliased read views differ");
    return measure(settings, compare_row);
}
}
