// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"

namespace bench {
using opt::Word;
using Swap = bool (*)(const std::uint8_t *, std::size_t, std::uint8_t *, std::size_t, Word, Word *);

Sample exercise(void *symbol, const Settings &settings) {
    auto swap = reinterpret_cast<Swap>(symbol);
    constexpr std::size_t samples = 64, bytes = 3 * samples;
    auto input = opt::bytes(bytes + 8, settings.seed);
    std::array<std::uint8_t, bytes + 2> output;
    output.fill(0x75);
    auto convert = [&](Word i) {
        Word written;
        require(swap(input.data() + i % 8, bytes, output.data() + 1, bytes, 24, &written), "PCM row refused");
        return written + output[1 + i % bytes];
    };
    for (std::size_t offset = 0; offset < 8; ++offset) {
        Word witness = convert(offset);
        require(witness == bytes + output[1 + offset], "wrong PCM byte count");
        for (std::size_t sample = 0; sample < samples; ++sample) {
            for (std::size_t lane = 0; lane < 3; ++lane) {
                require(output[1 + 3 * sample + lane] == input[offset + 3 * sample + 2 - lane], "wrong PCM permutation");
            }
        }
        require(output.front() == 0x75 && output.back() == 0x75, "wrote outside destination");
    }
    auto unchanged = output;
    Word written = 91;
    require(!swap(input.data(), bytes - 1, output.data() + 1, bytes, 24, &written) &&
            written == 91 && output == unchanged, "incomplete PCM sample wrote output");
    require(!swap(input.data(), bytes, output.data() + 1, bytes - 1, 24, &written) &&
            written == 91 && output == unchanged, "short output partially converted");
    return measure(settings, convert);
}
}
