// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace records {
using Word = std::uint64_t;
using Byte = std::uint8_t;
enum class Result { field, cursor, record, links };
using Leaf = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Word, Word, Word *);
using Links = bool (*)(const Byte *, std::size_t, Word *);

template<Result result>
Word reference(const Byte *data, std::size_t bytes, Word cursor, Word limit) {
    if constexpr (result == Result::links) return bytes && bytes % 12 == 0;
    Word value = 177;
    while (cursor < limit) {
        if (cursor >= bytes || bytes - cursor < 2) {
            return result == Result::cursor ? cursor : value;
        }
        value = (Word(data[cursor]) << 8) | data[cursor + 1];
        cursor += 2;
        if (bytes - cursor < 4) return value;
        value = Word(data[cursor]) | (Word(data[cursor+1]) << 8) |
                (Word(data[cursor+2]) << 16) | (Word(data[cursor+3]) << 24);
        cursor += 4;
    }
    return result == Result::record ? value : 1;
}

template<Result result>
bench::Sample run(void *symbol, const bench::Settings &settings) {
    const auto separator = settings.shape.find('-');
    Word rows = 0;
    auto parsed = std::from_chars(settings.shape.data(), settings.shape.data() + separator, rows);
    bench::require(parsed.ec == std::errc{}, "invalid record count");
    const auto tail = settings.shape.substr(separator + 1);
    const Word size = rows * (result == Result::links ? 12 : 6);
    Word visible = size;
    if (tail == "short-first") visible = size - 5;
    if (tail == "short-second") visible = size - 2;
    if (tail == "early") visible = 2;
    std::vector<Byte> data(size + 80);
    for (std::size_t i = 0; i < data.size(); ++i) data[i] = Byte(i * 71 + 23);

    auto evaluate = [&](const Byte *p, Word length, Word start, Word limit, Word *output) {
        if constexpr (result == Result::links)
            return reinterpret_cast<Links>(symbol)(p, length, output);
        return reinterpret_cast<Leaf>(symbol)(p, length, nullptr, 0, start, limit, output);
    };
    auto call = [&](Word i) {
        const Word slot = (i + settings.seed) & 31;
        const Word start = result == Result::links ? 0 : slot % 3;
        Word output = 0;
        if (!evaluate(data.data() + (slot & 7), visible + start, start, size + start, &output))
            throw std::runtime_error("valid record ABI refused");
        return output;
    };
    for (Word slot = 0; slot < 32; ++slot) {
        const Word start = result == Result::links ? 0 : slot % 3;
        bench::require(call(slot - settings.seed) ==
                       reference<result>(data.data() + (slot & 7), visible + start, start, size + start),
                       "record result differs from the scalar scan");
    }
    if constexpr (result != Result::links) {
        Word output = 0;
        bench::require(evaluate(nullptr, 0, UINT64_MAX, UINT64_MAX, &output) &&
                       output == reference<result>(nullptr, 0, UINT64_MAX, UINT64_MAX),
                       "empty full-width range produced the wrong result");
    }
    alignas(Word) std::array<Word, 2> overlap{177, 41};
    bench::require(!evaluate(reinterpret_cast<const Byte *>(overlap.data()), sizeof(overlap),
                             0, 1, overlap.data()) && overlap[0] == 177,
                   "overlapping output was published");
    return bench::measure(settings, call);
}
}
