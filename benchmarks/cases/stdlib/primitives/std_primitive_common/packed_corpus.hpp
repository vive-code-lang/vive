#pragma once
#include "bench.hpp"
#include <cstddef>
#include <cstdint>
#include <vector>

namespace packed {
using Word = std::uint64_t;
using Key = std::vector<std::uint8_t>;

inline Word fold(Word h, Word value) { return h*33 + value; }
inline Word fold_key(Word h, const Key &key) {
    h = fold(h, key.size());
    for (auto byte : key) h = fold(h, byte);
    return h;
}
inline void append_key(Key &wire, const Key &key) {
    wire.push_back(static_cast<std::uint8_t>(key.size()));
    wire.insert(wire.end(), key.begin(), key.end());
}
inline Key index_key(std::uint32_t rank, bool wide) {
    Key key{'t', static_cast<std::uint8_t>(rank >> 8)};
    if (wide) for (int j = 0; j < 8; ++j) { key.push_back(0); key.push_back(255); }
    for (int shift = 24; shift >= 0; shift -= 8) key.push_back(rank >> shift);
    for (unsigned j = 0; j <= (rank & 3); ++j) key.push_back(rank + j*31);
    return key;
}
inline Key lookup_key(std::uint32_t rank, bool wide) {
    Key key{'r', '/'};
    constexpr std::string_view shared = "scan/shared/path/";
    if (wide) key.insert(key.end(), shared.begin(), shared.end());
    constexpr char hex[] = "0123456789abcdef";
    for (int shift = 12; shift >= 0; shift -= 4) key.push_back(hex[(rank >> shift) & 15]);
    for (unsigned j = 0; j <= (rank & 3); ++j) key.push_back('a'+(rank+j)%26);
    return key;
}
inline unsigned permutation(unsigned i, unsigned count, Word seed) {
    return (i*UINT32_C(2654435761) + 109 + static_cast<unsigned>(seed)) & (count-1);
}
}
