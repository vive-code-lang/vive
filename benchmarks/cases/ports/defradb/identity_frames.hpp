// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <fstream>
#include <vector>

namespace identity {
using Byte = std::uint8_t;

inline std::uint32_t read_count(std::istream &input) {
    std::array<Byte,4> bytes{};
    input.read(reinterpret_cast<char *>(bytes.data()),bytes.size());
    return std::uint32_t(bytes[0]) | std::uint32_t(bytes[1]) << 8 |
           std::uint32_t(bytes[2]) << 16 | std::uint32_t(bytes[3]) << 24;
}

template<std::size_t N>
struct Record {
    std::vector<Byte> input;
    std::array<Byte,N> expected;
};

template<std::size_t N>
std::vector<Record<N>> read_frames(const char *path) {
    std::ifstream input(path,std::ios::binary);
    auto count = read_count(input);
    bench::require(count == 59, "expected the 59 stored identities");
    std::vector<Record<N>> rows(count);
    for (auto &row : rows) {
        row.input.resize(read_count(input));
        input.read(reinterpret_cast<char *>(row.expected.data()),row.expected.size());
        input.read(reinterpret_cast<char *>(row.input.data()),row.input.size());
    }
    bench::require(input.good() && input.peek() == EOF, "incomplete stored identity frames");
    return rows;
}
} // namespace identity
