// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <cstring>

// std::to_chars supplies the shortest correctly rounded significand. Go's
// JSON encoder chooses fixed notation for 1e-6 <= abs(x) < 1e21 and for zero.
extern "C" bool rest_finite_float_json(uint64_t bits, uint8_t *out, size_t capacity,
                                       uint64_t *written) {
    double value;
    std::memcpy(&value, &bits, sizeof(value));
    char scientific[32];
    const auto token = std::to_chars(scientific, scientific + sizeof(scientific),
                                     value, std::chars_format::scientific);
    if (token.ec != std::errc{}) return false;
    const char *mantissa = scientific;
    char result[40], *next = result;
    if (*mantissa == '-') {
        *next++ = '-';
        ++mantissa;
    }
    const char *e = mantissa;
    char digits[24];
    size_t count = 0;
    while (*e != 'e') {
        if (*e != '.') digits[count++] = *e;
        ++e;
    }
    const char *power = e + 2;
    while (power + 1 < token.ptr && *power == '0') ++power;
    uint64_t magnitude = bits & UINT64_C(0x7fffffffffffffff);
    if (magnitude && (magnitude < UINT64_C(0x3eb0c6f7a0b5ed8d) ||
                      magnitude >= UINT64_C(0x444b1ae4d6e2ef50))) {
        std::memcpy(next, mantissa, e + 2 - mantissa);
        next += e + 2 - mantissa;
        std::memcpy(next, power, token.ptr - power);
        next += token.ptr - power;
    } else {
        unsigned exponent = 0;
        for (const char *p = power; p < token.ptr; ++p) exponent = exponent * 10 + (*p - '0');
        if (e[1] == '-') {
            *next++ = '0';
            *next++ = '.';
            for (unsigned i = 1; i < exponent; ++i) *next++ = '0';
            std::memcpy(next, digits, count);
            next += count;
        } else {
            size_t i = 0;
            for (; i <= exponent; ++i) *next++ = i < count ? digits[i] : '0';
            if (i < count) {
                *next++ = '.';
                std::memcpy(next, digits + i, count - i);
                next += count - i;
            }
        }
    }
    size_t size = next - result;
    if (size > capacity) return false;
    std::memcpy(out, result, size);
    *written = size;
    return true;
}
