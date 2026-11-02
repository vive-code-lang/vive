// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "views.hpp"

extern "C" bool cpp_format_cvg_count(const std::uint8_t *bytes, std::size_t length,
                                     std::uint64_t prior, std::uint64_t sum,
                                     std::uint64_t *size, std::uint64_t *checksum, std::uint64_t *status) {
    using namespace format;
    if (!admit(read(bytes, length), out(size), out(checksum), out(status))) return false;
    const auto extent = prior + length;
    *size = extent;
    if (extent > UINT32_MAX) {
        *checksum = sum;
        *status = UINT64_C(0) - 1094995529;
    } else {
        std::uint32_t total = static_cast<std::uint32_t>(sum);
        for (std::size_t i = 0; i < length; ++i) total += bytes[i];
        *checksum = total;
        *status = 0;
    }
    return true;
}
