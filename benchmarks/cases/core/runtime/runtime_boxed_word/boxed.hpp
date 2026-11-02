#pragma once
#include <array>
#include <cstdint>
#include <memory>
#include <vector>

using Word = std::uint64_t;
using Pair = std::unique_ptr<std::array<Word, 2>>;

template<class Item, class Make, class Tag>
bool boxed_work(Word n, Word spare, Word base, Word *out, Make make, Tag tag) {
    std::vector<Item> values;
    values.reserve(n + spare);
    for (Word i = 0; i < n; ++i) values.push_back(make(base + i));
    values.shrink_to_fit();
    auto restored = std::move(values);
    Word digest = 7;
    while (!restored.empty()) {
        digest = 33 * digest + tag(restored.back());
        restored.pop_back();
    }
    *out = digest;
    return true;
}
