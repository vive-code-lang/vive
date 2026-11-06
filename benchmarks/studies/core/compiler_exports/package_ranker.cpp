// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <vector>

namespace {
using Bytes = std::vector<std::uint8_t>;
using Rank = bool (*)(const std::uint8_t *, std::size_t, const std::uint8_t *, std::size_t,
                      std::uint64_t *, std::uint64_t *);

void append_word(Bytes &bytes, std::uint64_t word) {
    for (unsigned shift = 0; shift < 64; shift += 8)
        bytes.push_back(static_cast<std::uint8_t>(word >> shift));
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto rank = reinterpret_cast<Rank>(symbol);
    const unsigned candidates = std::stoul(std::string(settings.shape));
    Bytes conditions;
    for (unsigned field : {3, 7}) {
        append_word(conditions, field);
        conditions.insert(conditions.end(), {1, 0}); // Equality, no wrapper.
    }
    std::array<Bytes, 4> indexes;
    std::array<unsigned, 4> winners;
    for (unsigned i = 0; i < indexes.size(); ++i) {
        winners[i] = 1 + (i * (candidates - 1) + 1) / 3;
        for (unsigned ordinal = 1; ordinal <= candidates; ++ordinal) {
            indexes[i].push_back(4); // Every candidate has a row-count estimate.
            append_word(indexes[i], ordinal == winners[i] ? 0 : ordinal);
            append_word(indexes[i], 16);
            for (unsigned field : {3, 7}) append_word(indexes[i], field);
        }
    }
    auto decide = [&](std::uint64_t i) {
        const auto &data = indexes[i % indexes.size()];
        std::uint64_t selected = 0, wide = 0;
        bool ok = rank(data.data(), data.size(), conditions.data(), conditions.size(), &selected, &wide);
        return ok && !wide ? selected : UINT64_MAX;
    };
    for (unsigned i = 0; i < indexes.size(); ++i)
        require(decide(i) == winners[i], "ranker did not select the unique lowest estimate");
    auto sample = measure(settings, decide);
    std::uint64_t expected = 0;
    for (auto calls : {settings.calls, std::min<std::uint64_t>(64, settings.calls)})
        for (unsigned i = 0; i < indexes.size(); ++i)
            expected += winners[i] * (calls / 4 + (i < calls % 4));
    require(sample.checksum == expected, "ranker checksum mismatch");
    return sample;
}
