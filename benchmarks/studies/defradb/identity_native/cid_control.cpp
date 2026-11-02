// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <cstddef>
#include <cstdint>

// Cross the two source-level choices in the checked formatter and the native
// references. All four variants expose the original checked buffer ABI.
template<bool table>
static std::uint8_t encode_digit(unsigned value) {
    constexpr char digits[] = "abcdefghijklmnopqrstuvwxyz234567";
    if constexpr (table) return digits[value];
    return value < 26 ? value + 97 : value + 24;
}

template<bool grouped, bool table>
static bool format(const std::uint8_t *frame, std::size_t size, std::uint8_t *out,
                   std::size_t capacity, std::uint64_t *written) {
    if (size > 86 || capacity < 1 + (8 * size + 4) / 5) return false;
    std::size_t dest = 1;
    std::size_t bit = 0;
    out[0] = 'b';
    if constexpr (grouped) {
        for (std::size_t pos = 0; size - pos >= 5; pos += 5) {
            const std::uint64_t block = (std::uint64_t(frame[pos]) << 32) |
                (std::uint64_t(frame[pos + 1]) << 24) | (std::uint64_t(frame[pos + 2]) << 16) |
                (std::uint64_t(frame[pos + 3]) << 8) | frame[pos + 4];
            for (unsigned j = 0; j != 8; ++j)
                out[dest++] = encode_digit<table>((block >> (35 - 5*j)) & 31);
            bit += 40;
        }
    }
    for (; bit < size * 8; bit += 5) {
        const auto index = bit / 8;
        unsigned pair = unsigned(frame[index]) << 8;
        if (index + 1 < size) pair |= frame[index + 1];
        out[dest++] = encode_digit<table>((pair >> (11 - (bit & 7))) & 31);
    }
    *written = dest;
    return true;
}

#define ENTRY(name, grouped, table) \
extern "C" bool name(const std::uint8_t *p, std::size_t n, std::uint8_t *d, \
                     std::size_t capacity, std::uint64_t *written) { \
    return format<grouped, table>(p,n,d,capacity,written); \
}

ENTRY(digit_arithmetic, false, false)
ENTRY(digit_table, false, true)
ENTRY(group_arithmetic, true, false)
ENTRY(group_table, true, true)
