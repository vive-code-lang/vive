// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <optional>
#include <vector>

namespace policy {
using Word = std::uint64_t;
using Entry = bool (*)(const Word *, std::size_t, Word *);

template<std::size_t N>
using Frame = std::array<Word, N>;

template<std::size_t N>
void check(Entry entry, Frame<N> frame, std::optional<Word> expected,
           std::size_t count = N) {
    const auto original = frame;
    Word action = UINT64_MAX;
    const bool ok = entry(frame.data(), count, &action);
    bench::require(ok == expected.has_value() && action == expected.value_or(UINT64_MAX),
                   "unexpected policy status or action");
    bench::require(frame == original, "policy modified its borrowed frame");
}

template<std::size_t N>
void check_refusals(Entry entry) {
    Frame<N + 1> frame{};
    for (std::size_t count = 0; count < N; ++count)
        check(entry, frame, std::nullopt, count);
    Word out = UINT64_MAX;
    const auto misaligned = reinterpret_cast<const Word *>(
        reinterpret_cast<const unsigned char *>(frame.data()) + 1);
    const auto wrapping = reinterpret_cast<const Word *>(UINTPTR_MAX - (sizeof(Word) - 1));
    const auto original = frame;
    bench::require(!entry(nullptr, N, &out) && !entry(misaligned, N, &out) &&
                   !entry(wrapping, N, &out) && !entry(frame.data(), SIZE_MAX, &out) &&
                   !entry(frame.data(), N, nullptr) &&
                   !entry(frame.data(), frame.size(), &frame.front()) &&
                   !entry(frame.data(), frame.size(), &frame.back()) &&
                   frame == original && out == UINT64_MAX,
                   "invalid or overlapping policy frame accepted");
}

template<std::size_t N, class Expected>
bench::Sample replay(Entry entry, const bench::Settings &settings,
                     const std::vector<Frame<N>> &frames, Expected expected) {
    for (std::size_t step = 0; step < frames.size(); ++step)
        check(entry, frames[step], expected(step));
    return bench::measure(settings, [&](std::uint64_t) {
        Word checksum = 0;
        for (const auto &frame : frames) {
            Word action = UINT64_MAX;
            const bool ok = entry(frame.data(), frame.size(), &action);
            checksum += action + static_cast<Word>(ok);
        }
        return checksum;
    });
}
} // namespace policy
