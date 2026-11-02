// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "byte_abi.hpp"

extern "C" bool cpp_db_cbor_head(std::uint64_t major, std::uint64_t value,
                                 std::uint8_t *output, std::size_t capacity, std::uint64_t *written) {
    if (!byte_abi::with_result(output, capacity, written) || major > 6) return false;
    std::size_t width = 0;
    std::uint8_t tag = value;
    if (value >= 24) {
        width = value <= UINT8_MAX ? 1 : value <= UINT16_MAX ? 2 : value <= UINT32_MAX ? 4 : 8;
        tag = width == 1 ? 24 : width == 2 ? 25 : width == 4 ? 26 : 27;
    }
    if (width + 1 > capacity) return false;
    output[0] = (major << 5) | tag;
    for (std::size_t i = width; i > 0; --i) {
        output[i] = static_cast<std::uint8_t>(value);
        value >>= 8;
    }
    *written = width + 1;
    return true;
}
