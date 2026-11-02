// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"

namespace bench {
using opt::Word;
using Convert = bool (*)(const std::uint8_t *, std::size_t, std::uint8_t *, std::size_t, Word, Word *);

Sample exercise(void *symbol, const Settings &settings) {
    auto convert = reinterpret_cast<Convert>(symbol);
    constexpr std::size_t bytes = 3 * 64;
    auto input = opt::bytes(bytes, settings.seed);
    auto masks = opt::words(16, settings.seed);
    for (auto &mask : masks) mask &= 0xffffff;
    std::array<std::uint8_t, bytes> output;
    auto apply = [&](Word i) {
        Word written;
        require(convert(input.data(), bytes, output.data(), bytes, masks[i % masks.size()], &written), "map refused");
        require(written == bytes, "map returned wrong width");
        return written + output[i % bytes];
    };
    for (std::size_t row = 0; row < masks.size(); ++row) {
        apply(row);
        for (std::size_t i = 0; i < bytes; i += 3) {
            Word value = ((Word(input[i]) << 16) | (Word(input[i + 1]) << 8) | input[i + 2]) ^ masks[row];
            for (std::size_t j = 0; j < 3; ++j)
                require(output[i + j] == ((value >> (8 * j)) & 255), "wrong captured mask or endian conversion");
        }
    }
    auto previous = output;
    Word written = 91;
    require(!convert(input.data(), bytes, output.data(), bytes, 1 << 24, &written) &&
            written == 91 && output == previous, "out-of-layout value wrote output");
    require(convert(nullptr, 0, nullptr, 0, 1 << 24, &written) && written == 0,
            "empty map evaluated its worker");
    return measure(settings, apply);
}
}
