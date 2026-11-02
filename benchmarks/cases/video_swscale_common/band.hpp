// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <fstream>
#include <iterator>
#include <vector>

namespace swscale {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Convert = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word, Word *);

inline std::vector<Byte> read_frame(std::string_view shape, const char *extension) {
    std::ifstream file(std::string(shape) + extension, std::ios::binary);
    bench::require(file.good(), "missing captured FFmpeg frame");
    return {std::istreambuf_iterator<char>(file), {}};
}

template<std::size_t N>
bench::Sample exercise(void *symbol, const bench::Settings &settings, const std::array<std::string_view, N> &shapes) {
    const auto shape = std::find(shapes.begin(), shapes.end(), settings.shape);
    bench::require(shape != shapes.end(), "unknown swscale band");
    const Word mode = static_cast<Word>(shape - shapes.begin());
    const auto input = read_frame(settings.shape, ".input");
    const auto expected = read_frame(settings.shape, ".stock");
    constexpr Byte guard = 0xd6;
    std::vector<Byte> output(expected.size() + 8, guard);
    const auto convert = reinterpret_cast<Convert>(symbol);
    Word written = UINT64_MAX;
    bench::require(convert(input.data(), input.size(), output.data(), output.size(), mode, &written)
        && written == expected.size() && std::equal(expected.begin(), expected.end(), output.begin())
        && std::all_of(output.begin() + expected.size(), output.end(), [](Byte x) { return x == guard; }),
        "stock FFmpeg output, extent, or guard differs");
    std::fill(output.begin(), output.end(), guard);
    written = UINT64_MAX;
    bench::require(!convert(input.data(), input.size() - 1, output.data(), expected.size(), mode, &written)
        && !convert(input.data(), input.size(), output.data(), expected.size() - 1, mode, &written)
        && !convert(input.data(), input.size(), output.data(), expected.size(), N, &written)
        && !convert(input.data(), input.size(), output.data(), expected.size(), mode, nullptr)
        && written == UINT64_MAX && std::all_of(output.begin(), output.end(), [](Byte x) { return x == guard; }),
        "invalid frame wrote output");
    auto alias = input;
    bench::require(!convert(alias.data(), alias.size(), alias.data(), alias.size(), mode, &written)
        && alias == input && written == UINT64_MAX, "overlapping frame accepted");
    return bench::measure(settings, [&](Word i) {
        bool ok = convert(input.data(), input.size(), output.data(), expected.size(), mode, &written);
        return Word(ok) + written + output[i % expected.size()];
    });
}
} // namespace swscale
