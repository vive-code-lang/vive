#pragma once
#include <algorithm>
#include <cstdint>
#include <memory>
#include <span>
#include <vector>
using Word = std::uint64_t;
extern "C" bool slice_clock_elapsed(Word, Word *);
extern "C" bool rotation_meter(Word);
inline Word drain(std::span<const Word> data, Word h) {
    for (auto i = data.rbegin(); i != data.rend(); ++i) h = h*33 + *i;
    return h;
}
inline std::vector<Word> make_words(Word n, Word stride, Word base) {
    std::vector<Word> data;
    data.reserve(n);
    for (Word i = 0; i < n; ++i) data.push_back(i*stride+base);
    return data;
}
