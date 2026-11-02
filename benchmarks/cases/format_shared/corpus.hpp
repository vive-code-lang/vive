#pragma once
#include "bench.hpp"
#include "views.hpp"
#include <vector>

namespace format {
template<std::size_t N> struct Frame {
    std::vector<Byte> bytes;
    std::array<Word, N> expected;
    Word arg = 0;
    Word arg2 = 0;
};

enum class Layout { ascending, descending, scattered };

template<std::size_t N, class Operation>
bench::Sample parse(const bench::Settings &settings, const std::vector<Frame<N>> &records,
                    Operation operation, Layout layout = Layout::ascending) {
    std::array<Word, 2 * N> storage{};
    std::array<Word *, N> results{};
    for (std::size_t i = 0; i < N; ++i) {
        auto slot = layout == Layout::scattered ? i * 2 : (layout == Layout::descending ? N - i - 1 : i);
        results[i] = &storage[slot];
    }
    for (const auto &record : records) {
        for (std::size_t i = 0; i < N; ++i) *results[i] = ~record.expected[i];
        bench::require(operation(record, results), "record refused");
        for (std::size_t i = 0; i < N; ++i)
            bench::require(*results[i] == record.expected[i], "incorrect decoded field");
    }
    const auto start = settings.seed % records.size();
    return bench::measure(settings, [&](Word i) {
        const bool ok = operation(records[(i + start) % records.size()], results);
        return *results.front() + 3 * *results.back() + ok;
    });
}
}
