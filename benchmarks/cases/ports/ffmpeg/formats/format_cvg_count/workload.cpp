// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <numeric>
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    using Fn = bool (*)(const std::uint8_t *, std::size_t, Word, Word, Word *, Word *, Word *);
    auto count = reinterpret_cast<Fn>(symbol);
    const bool carry = settings.shape == "carry-65536";
    const std::size_t length = settings.shape == "single-16" ? 16 : 65536;
    std::vector<std::uint8_t> packet(length);
    for (std::size_t i = 0; i < length; ++i) packet[i] = carry ? 255 : (i * 31 + 13) & 255;
    const Word initial_size = 8 + (carry ? 257 * length : 0);
    const Word initial_sum = (1 + (carry ? 257 * length * 255 : 0)) & UINT32_MAX;
    const Word packet_sum = std::accumulate(packet.begin(), packet.end(), Word{0});
    std::array<Word, 3> output{};
    auto invoke = [&](const std::uint8_t *data, std::size_t n, Word prior, Word sum) {
        return count(data, n, prior, sum, &output[0], &output[1], &output[2]);
    };
    require(invoke(packet.data(), length, initial_size, initial_sum) &&
            output == std::array<Word, 3>{initial_size + length, (initial_sum + packet_sum) & UINT32_MAX, 0},
            "CVG extent or checksum differs");
    require(invoke(packet.data(), length, UINT32_MAX, UINT64_MAX) &&
            output == std::array<Word, 3>{UINT32_MAX + length, UINT64_MAX, Word{0} - 1094995529},
            "CVG overflow changed the carried checksum");
    require(invoke(nullptr, 0, 0, UINT64_MAX) && output == std::array<Word, 3>{0, UINT32_MAX, 0},
            "empty CVG packet checksum");
    auto saved = output;
    require(!count(packet.data(), length, 0, 0, &output[0], &output[0], &output[2]) && output == saved,
            "CVG overlapping result words");
    return measure(settings, [&](Word) {
        const bool ok = invoke(packet.data(), length, initial_size, initial_sum);
        return ok + output[0] + output[1] + output[2];
    });
}
