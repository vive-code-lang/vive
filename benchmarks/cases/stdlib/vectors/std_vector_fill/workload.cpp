// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "pair.hpp"
#include <array>
#include <random>

static uint64_t packed(Pair p) { return uint64_t(p.left) << 32 | p.right; }

bench::Sample bench::exercise(void *symbol, const Settings &s) {
    using Fill = bool (*)(uint64_t, uint64_t, const Span *, size_t, Pair *, size_t);
    const auto fill = reinterpret_cast<Fill>(symbol);
    const auto split = s.shape.find('-');
    const bool fresh = s.shape.substr(0, split) == "fresh";
    const auto count = std::stoul(std::string(s.shape.substr(split + 1)));
    std::mt19937_64 random(s.seed);
    std::array<Span, 64> spans;
    std::array<Pair, 64> seen, expected;
    expected.fill({1, 3});
    for (size_t i = 0; i < spans.size(); ++i) {
        auto start = random() % (count + 1);
        auto pick = random() % (fresh ? start + count : 2 * count);
        if (i == 0) { start = count; pick = 2 * count - 1; }
        if (i == 1) { start = 1; pick = fresh ? count : 2 * count - 1; }
        if (i == 2) { start = count; pick = 0; }
        spans[i] = {start, pick, {uint32_t(random()), uint32_t(random())}};
        // The last span covering the pick wins. A fresh row always keeps its prefix.
        for (size_t j = i + 1; j-- > 0;) {
            if (pick >= spans[j].start && pick < spans[j].start + count) {
                expected[i] = spans[j].value;
                break;
            }
        }
    }
    auto run = [&] { return fill(count, fresh, spans.data(), spans.size(), seen.data(), seen.size()); };
    auto check = [&](Span last, bool ok) {
        spans.back() = last;
        const Pair untouched{1, 2};
        seen.fill(untouched);
        require(run() == ok, "wrong fill status");
        for (size_t i = 0; i < seen.size(); ++i) {
            Pair want = !ok && i + 1 == seen.size() ? untouched : expected[i];
            require(packed(seen[i]) == packed(want), "wrong sample after fill");
        }
    };
    Span last = spans.back();
    check({count + 1, 0, {}}, false);
    check({0, fresh ? count : 2 * count, {}}, false);
    check(last, true);
    return measure(s, [&](uint64_t i) {
        require(run(), "fill refused");
        return packed(seen[i % seen.size()]);
    });
}
