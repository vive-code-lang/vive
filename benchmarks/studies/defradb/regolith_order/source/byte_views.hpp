#pragma once

#include <algorithm>
#include <compare>
#include <cstdint>
#include <span>

using Bytes = std::span<const uint8_t>;

inline uint32_t length(Bytes header, size_t offset) {
    return uint32_t(header[offset]) | uint32_t(header[offset + 1]) << 8 |
           uint32_t(header[offset + 2]) << 16 | uint32_t(header[offset + 3]) << 24;
}

inline std::strong_ordering compare(Bytes left, Bytes right) {
    return std::lexicographical_compare_three_way(left.begin(), left.end(), right.begin(), right.end());
}
