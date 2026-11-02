// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <random>

namespace {
using Word = std::uint64_t;
using Byte = std::uint8_t;
using Match = bool (*)(Byte *, std::size_t, Word, Word, Word, Word *);
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    require(settings.shape == "overlap", "unknown Regolith match");
    const auto match = reinterpret_cast<Match>(symbol);
    constexpr std::size_t match_len = 96;
    // Four legal overlapping match distances. The LZ4 caller handles offset one separately.
    constexpr std::array<std::size_t, 4> distances{2, 4, 8, 13};
    std::array<std::array<Byte, 128>, 4> rows{};
    std::mt19937_64 random(settings.seed);
    for (std::size_t k = 0; k < rows.size(); ++k) {
        auto &row = rows[k];
        for (auto &v : row) v = static_cast<Byte>(random());
        const auto original = row;
        auto expected = original;
        const auto distance = distances[k];
        for (std::size_t i = 0; i < match_len; ++i) expected[distance + i] = original[i % distance];
        Word next = UINT64_MAX;
        require(match(row.data(), row.size(), 0, match_len, distance, &next) &&
                next == distance + match_len && row == expected, "incorrect overlapping LZ4 match");
        auto short_row = original;
        next = UINT64_MAX;
        require(!match(short_row.data(), distance + 3, 0, match_len, distance, &next) &&
                next == UINT64_MAX, "short LZ4 destination accepted");
        auto short_expected = original;
        std::copy_n(expected.begin() + distance, 3, short_expected.begin() + distance);
        require(short_row == short_expected, "LZ4 refusal did not preserve copied prefix");
        row = original;
    }
    Word next = UINT64_MAX;
    require(match(nullptr, 0, 3, 3, 91, &next) && next == 91 &&
            !match(nullptr, 1, 0, 1, 0, &next) &&
            !match(reinterpret_cast<Byte *>(&next), sizeof next, 0, 1, 1, &next) && next == 91,
            "incorrect LZ4 admission");
    return measure(settings, [&](Word i) {
        const auto k = i % rows.size();
        const auto distance = distances[k];
        auto &row = rows[k];
        Word cursor = 0;
        const bool ok = match(row.data(), row.size(), 0, match_len, distance, &cursor);
        return cursor + row[distance + match_len - 1] + ok;
    });
}
