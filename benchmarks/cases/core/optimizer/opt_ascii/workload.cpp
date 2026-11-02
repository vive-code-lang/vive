// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "opt_driver.hpp"

namespace bench {
using opt::Word;
using Scan = bool (*)(std::uint8_t *, std::size_t, Word, Word, Word *);

Sample exercise(void *symbol, const Settings &settings) {
    auto scan = reinterpret_cast<Scan>(symbol);
    constexpr std::size_t width = 104, rows = 32, start = 4, stop = start + 96;
    auto data = opt::bytes(width * rows, settings.seed);
    for (auto &byte : data) byte &= 127;
    bool early = settings.shape == "break";
    if (early) {
        for (std::size_t row = 0; row < rows; ++row) data[row * width + start + 17] |= 128;
    }
    auto scan_row = [&](Word i) {
        auto *row = data.data() + (i % rows) * width;
        Word out;
        require(scan(row, width, stop, start, &out), "ASCII row refused");
        return out;
    };
    for (Word i = 0; i < rows; ++i) {
        auto *row = data.data() + i * width;
        std::array<std::uint8_t, width> expected;
        std::copy(row, row + width, expected.begin());
        auto end = early ? start + 18 : stop;
        auto last = expected[end - 1];
        if (early) expected[0] = last;
        require(scan_row(i) == ((end << 8) ^ last), "lost final byte or cursor");
        require(std::equal(row, row + width, expected.begin()), "wrong mismatch write");
    }
    std::array<std::uint8_t, 3> short_row{1, 2, 3};
    Word refused = 91;
    require(!scan(short_row.data(), 3, 4, 1, &refused) && refused == 91 && short_row[0] == 3,
            "wrong short-input witness");
    require(scan(nullptr, 0, 0, 0, &refused) && refused == 231, "wrong empty input witness");
    return measure(settings, scan_row);
}
}
