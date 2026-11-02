#pragma once
#include "bench.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <tuple>

namespace vector_bench {
using Word = std::uint64_t;

template<std::size_t N>
struct Case {
    std::string_view shape;
    std::array<Word, N> args;
    Word expected;
    bool accepted = true;
};

template<class Kernel, std::size_t N, std::size_t M>
bench::Sample exercise(Kernel kernel, const bench::Settings &settings, const Case<N> (&cases)[M]) {
    const Case<N> *selected = nullptr;
    auto invoke = [&](const Case<N> &input, Word *out) {
        return std::apply([&](auto... arg) { return kernel(arg..., out); }, input.args);
    };
    for (const auto &input : cases) {
        if (input.shape == settings.shape) selected = &input;
        if (!input.shape.empty() && input.shape != settings.shape) continue;
        constexpr Word sentinel = UINT64_C(0xd48a7ec219bf6035);
        Word result = sentinel;
        bench::require(invoke(input, &result) == input.accepted, "wrong collection outcome");
        bench::require(result == (input.accepted ? input.expected : sentinel), "wrong collection digest or write on refusal");
    }
    bench::require(selected != nullptr, "unknown collection shape");
    return bench::measure(settings, [&](Word) {
        Word result;
        bench::require(invoke(*selected, &result), "collection workload refused");
        return result;
    });
}
} // namespace vector_bench
