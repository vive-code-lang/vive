// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>

extern bool vive_permute(const uint8_t *, size_t, uint8_t *, size_t);

uint64_t tile_batch(const uint8_t *src, size_t n, uint8_t *dst, size_t cap, unsigned calls) {
    uint64_t sum = 0;
    for (unsigned i = 0; i < calls; ++i) {
        if (!vive_permute(src, n, dst, cap)) return UINT64_MAX;
        sum += dst[i % cap];
    }
    return sum;
}
