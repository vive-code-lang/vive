#pragma once
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <tuple>
#include <vector>

namespace vector_bench {
using Word = std::uint64_t;
struct Frame {
    std::vector<Word> words;
    Word result;
    bool accepted = true;
};
template<std::size_t N>
struct Input {
    std::string_view shape;
    std::array<Word, N> args;
};

template<class Kernel, class Model, std::size_t N, std::size_t M>
bench::Sample exercise_frame(Kernel kernel, const bench::Settings &settings,
                             const Input<N> (&cases)[M], Model model) {
    constexpr Word sentinel = UINT64_C(0xa5bd84036f97e142);
    const Input<N> *selected = nullptr;
    std::vector<Word> buffer;
    auto invoke = [&](const Input<N> &input, Word &result) {
        auto *bytes = reinterpret_cast<std::uint8_t *>(buffer.data() + 1);
        return std::apply([&](auto... args) {
            return kernel(bytes, (buffer.size() - 2) * sizeof(Word), args..., &result);
        }, input.args);
    };
    for (const auto &input : cases) {
        if (input.shape == settings.shape) selected = &input;
        if (!input.shape.empty() && input.shape != settings.shape) continue;
        auto expected = std::apply(model, input.args);
        buffer.assign(expected.words.size() + 2, sentinel);
        Word result = sentinel;
        bench::require(invoke(input, result) == expected.accepted, "wrong collection outcome");
        bench::require(result == (expected.accepted ? expected.result : sentinel), "wrong collection result word");
        if (!expected.accepted) std::fill(expected.words.begin(), expected.words.end(), sentinel);
        bench::require(std::equal(expected.words.begin(), expected.words.end(), buffer.begin() + 1),
                       "collection changed the wrong output words");
        bench::require(buffer.front() == sentinel && buffer.back() == sentinel, "collection wrote past the output");
    }
    bench::require(selected != nullptr, "unknown collection shape");
    buffer.resize(std::apply(model, selected->args).words.size() + 2);
    return bench::measure(settings, [&](Word) {
        Word result;
        bench::require(invoke(*selected, result), "collection workload refused");
        return result + buffer[1] + buffer[buffer.size() - 2];
    });
}
} // namespace vector_bench
