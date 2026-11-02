// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "byte_abi.hpp"

extern "C" bool cpp_db_regolith_match(std::uint8_t *bytes, std::size_t size,
        std::uint64_t start, std::uint64_t stop, std::uint64_t dest, std::uint64_t *next) {
    if (!byte_abi::with_result(bytes, size, next)) return false;
    for (; start < stop; ++start, ++dest) {
        if (start >= size || dest >= size) return false;
        bytes[dest] = bytes[start];
    }
    *next = dest;
    return true;
}
