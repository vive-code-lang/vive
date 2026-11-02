// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <optional>
#include <tuple>

namespace slice_bench {
using Word = std::uint64_t;

template<std::size_t N>
struct Trial {
    std::string_view shape;
    std::array<Word, N> arguments;
    std::optional<Word> expected;
};

template<std::size_t N>
bool invoke(void *symbol, const Trial<N>& trial, Word *out) {
    return std::apply([&](auto... words) {
        using Function = bool (*)(decltype(words)..., Word *);
        return reinterpret_cast<Function>(symbol)(words..., out);
    }, trial.arguments);
}

template<std::size_t N, std::size_t Count>
const Trial<N>& checked(void *symbol, const bench::Settings& settings, const Trial<N> (&trials)[Count]) {
    const Trial<N> *selected = nullptr;
    for (const auto& trial : trials) {
        if (!trial.shape.empty() && trial.shape != settings.shape) continue;
        // A refused scalar export must leave the caller's result word alone.
        constexpr Word sentinel = UINT64_C(0xd3adb33f98273154);
        Word digest = sentinel;
        bench::require(invoke(symbol, trial, &digest) == trial.expected.has_value(),
                       "wrong slice operation outcome");
        bench::require(digest == trial.expected.value_or(sentinel), "wrong slice operation digest");
        if (trial.shape == settings.shape) selected = &trial;
    }
    bench::require(selected != nullptr, "unknown slice workload shape");
    return *selected;
}

template<std::size_t N, std::size_t Count>
bench::Sample replay(void *symbol, const bench::Settings& settings, const Trial<N> (&trials)[Count]) {
    const auto& trial = checked(symbol, settings, trials);
    return bench::measure(settings, [&](Word) {
        Word digest = 0;
        bench::require(invoke(symbol, trial, &digest), "timed slice operation refused");
        return digest;
    });
}
} // namespace slice_bench
