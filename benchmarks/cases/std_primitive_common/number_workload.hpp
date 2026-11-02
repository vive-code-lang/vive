#pragma once
#include "bench.hpp"
#include <array>
#include <bit>
#include <cfenv>
#include <cstdint>

namespace numbers {
using Word = std::uint64_t;
inline bench::Sample exercise(void *symbol, const bench::Settings &settings) {
    using Project = bool (*)(Word, Word *);
    auto project = reinterpret_cast<Project>(symbol);
    const bool bits = settings.shape == "float", negative = settings.shape == "negative";
    Word state = settings.seed;
    std::array<Word, 256> inputs{};
    for (Word &value : inputs) {
        state = state*UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        value = negative ? state | (Word{1} << 63) : state;
    }
    Word answer = 0;
    for (Word value : inputs) {
        const Word expected = bits ? value : std::bit_cast<Word>(negative
            ? -static_cast<double>(Word{0}-value) : static_cast<double>(value));
        bench::require(project(value, &answer) && answer == expected, "Number binary64 projection");
    }
    const int saved = std::fegetround();
    bench::require(std::fesetround(FE_UPWARD) == 0, "set rounding mode");
    const bool accepted = project(inputs[0], &answer);
    std::fesetround(saved);
    bench::require(accepted == bits, "Number projection rounding-mode admission");
    return bench::measure(settings, [&](Word i) { project(inputs[i & 255], &answer); return answer; });
}
}
