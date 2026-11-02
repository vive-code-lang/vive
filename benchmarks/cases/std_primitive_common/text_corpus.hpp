#pragma once
#include "bench.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace primitive {
using Byte = std::uint8_t;
using Word = std::uint64_t;
constexpr std::size_t text_size = 256;

struct Scalar { std::size_t offset; Word value; };

struct Text {
    std::vector<Byte> storage;
    std::vector<Scalar> scalars;
    std::size_t pad;
    Byte *data() { return storage.data() + pad; }
    bool boundary(std::size_t offset) const {
        return offset == text_size || std::any_of(scalars.begin(), scalars.end(),
            [offset](const Scalar &s) { return s.offset == offset; });
    }
};

// Keep the byte alignment and the 1/2/3/4-byte scalar distribution of utf8/cost-driver.c.
inline Text text_corpus(std::string_view shape, Word seed) {
    const auto pad = static_cast<std::size_t>(seed & 7);
    Text text{std::vector<Byte>(pad + text_size), {}, pad};
    const bool mixed = shape.find("mixed") != shape.npos;
    const bool two = shape.find("two-byte") != shape.npos;
    constexpr Byte bytes[] = {65,194,162,66,240,159,153,130,230,152,159,195,169,67,68,69};
    constexpr Scalar pattern[] = {{0,65},{1,162},{3,66},{4,0x1f642},{8,0x661f},
                                  {11,233},{13,67},{14,68},{15,69}};
    if (mixed) {
        for (std::size_t base = 0; base < text_size; base += sizeof(bytes)) {
            std::copy_n(bytes, sizeof(bytes), text.data() + base);
            for (auto s : pattern) text.scalars.push_back({base + s.offset, s.value});
        }
    } else if (two) {
        for (std::size_t i = 0; i < text_size; i += 2) {
            text.data()[i] = 0xc3;
            text.data()[i+1] = 0xb1;
            text.scalars.push_back({i, 0xf1});
        }
    } else {
        for (std::size_t i = 0; i < text_size; ++i) {
            text.data()[i] = 'A';
            text.scalars.push_back({i, 'A'});
        }
    }
    return text;
}
}
