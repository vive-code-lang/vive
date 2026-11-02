// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <fstream>
#include <iterator>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Scan = bool (*)(const Byte*, std::size_t, Word, Word*);

bench::Sample bench::exercise(void* symbol, const Settings& settings) {
    const auto scan = reinterpret_cast<Scan>(symbol);
    const std::string shape(settings.shape);
    std::ifstream stream(shape + ".packet", std::ios::binary);
    const std::vector<Byte> packet{std::istreambuf_iterator<char>(stream), {}};
    const bool padded = shape == "imx30-pal";
    const std::size_t expected_size = padded ? 150000 : 5986;
    const Word expected_used = padded ? 121191 : expected_size;
    bench::require(packet.size() == expected_size, "wrong retained packet");

    Word used = 0;
    bench::require(scan(packet.data(), packet.size(), 0, &used) && used == expected_used,
                   "wrong borrowed prefix");
    bench::require(scan(packet.data(), packet.size(), 256, &used) && used == packet.size(),
                   "out-of-byte target changed the prefix");
    bench::require(scan(packet.data(), 0, 0, &used) && used == 0, "empty prefix");
    for (std::size_t suffix = 0; suffix <= 17; ++suffix) {
        std::vector<Byte> boundary(1 + suffix, 0x81);
        boundary.front() = 0x80;
        bench::require(scan(boundary.data(), boundary.size(), 0x81, &used) && used == 1,
                       "word or scalar suffix boundary");
    }

    return bench::measure(settings, [&](Word) {
        const bool ok = scan(packet.data(), packet.size(), 0, &used);
        return used + static_cast<Word>(ok);
    });
}
