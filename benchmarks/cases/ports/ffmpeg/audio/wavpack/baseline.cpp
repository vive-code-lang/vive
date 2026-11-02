// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>

extern "C" bool cpp_wavpack(const std::uint8_t *data, std::size_t length,
                            std::uint64_t pos, std::uint64_t gaps,
                            std::uint64_t *complete,
                            std::uint64_t *flags, std::uint64_t *next) {
    std::uint64_t packed = 1;
    unsigned count = 0;
    if (length <= UINT64_MAX / 8) {
        while (count < 16 && pos / 8 < length) {
            const auto bit = (data[pos / 8] >> (pos % 8)) & 1u;
            packed = (packed << 1) | bit;
            ++pos;
            if (++count < 16) {
                pos += gaps & 15;
                gaps >>= 4;
            }
        }
    }
    *complete = count == 16;
    *flags = packed;
    *next = pos;
    return true;
}
