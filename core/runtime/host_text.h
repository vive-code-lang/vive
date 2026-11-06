// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline bool vv_host_ends4(const uint8_t *a, const uint8_t *b, size_t n) {
    uint32_t first, other_first, last, other_last;
    memcpy(&first, a, 4);
    memcpy(&other_first, b, 4);
    memcpy(&last, a + n - 4, 4);
    memcpy(&other_last, b + n - 4, 4);
    return ((first ^ other_first) | (last ^ other_last)) == 0;
}

static inline uint64_t vv_host_block_difference(const uint8_t *a, const uint8_t *b, size_t bytes) {
    uint64_t difference = 0;
    for (size_t i = 0; i < bytes; i += sizeof(uint64_t)) {
        uint64_t x, y;
        memcpy(&x, a + i, sizeof x);
        memcpy(&y, b + i, sizeof y);
        difference |= x ^ y;
    }
    return difference;
}

static inline bool vv_host_ends(const uint8_t *a, const uint8_t *b, size_t n, size_t width) {
    return vv_host_block_difference(a, b, width) == 0 &&
           vv_host_block_difference(a + n - width, b + n - width, width) == 0;
}

// Keep the larger fixed-size comparisons outside loops over short host fields.
// Two possibly overlapping blocks cover the complete range, including unaligned input.
static __attribute__((noinline)) bool vv_host_other_text_equal(const uint8_t *a, const uint8_t *b, size_t n) {
    if (n <= 16 || n > 128) return memcmp(a, b, n) == 0;
    if (n <= 32) return vv_host_ends(a, b, n, 16);
    if (n <= 64) return vv_host_ends(a, b, n, 32);
    return vv_host_ends(a, b, n, 64);
}

static inline bool vv_host_equal_bytes(const uint8_t *a, const uint8_t *b, size_t n) {
    if (n >= 4 && n <= 8) {
        if (n == 8) return vv_host_block_difference(a, b, 8) == 0;
        return vv_host_ends4(a, b, n);
    }
    if (n >= 9 && n <= 16) {
        return (vv_host_block_difference(a, b, 8) |
                vv_host_block_difference(a + n - 8, b + n - 8, 8)) == 0;
    }
    return n == 0 || vv_host_other_text_equal(a, b, n);
}
