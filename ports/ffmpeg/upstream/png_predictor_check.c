/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "png_vive.h"

static uint8_t reference(unsigned kind, int a, int b, int c) {
    if (kind == 3) return (a + b) / 2;
    int p = a + b - c, pa = abs(p - a), pb = abs(p - b), pc = abs(p - c);
    if (pa <= pb && pa <= pc) return a;
    if (pb <= pc) return b;
    return c;
}

static void check(const uint8_t *src, uint8_t *row, const uint8_t *wanted,
                  size_t len, unsigned bpp, unsigned kind) {
    uint64_t written = UINT64_MAX;
    if (!vive_png_unfilter_inplace(src, len, row, len, kind, bpp, &written) ||
        written != len || memcmp(wanted, row, len)) {
        fprintf(stderr, "wrong output bpp=%u kind=%u len=%zu\n", bpp, kind, len);
        for (size_t i = 0; i < len; ++i) if (row[i] != wanted[i]) {
            fprintf(stderr, "first difference i=%zu got=%u expected=%u\n", i, row[i], wanted[i]);
            break;
        }
        exit(1);
    }
}

static void exhaustive(unsigned kind, unsigned bpp) {
    uint32_t limit = kind == 4 ? (1u << 24) : (1u << 16);
    uint8_t src[16], row[16], wanted[16];
    for (uint32_t i = 0; i < limit; i += bpp) {
        for (unsigned lane = 0; lane < bpp; ++lane) {
            // Multiplication by an odd constant permutes the complete domain.
            // Neighbor lanes get different high and low bytes.
            uint32_t x = (0x9e3779u * (i + lane) + 0x52c8fbu) & (limit - 1);
            int a, b, c;
            if (kind == 4) {
                a = x >> 16; b = (x >> 8) & 255; c = x & 255;
            } else {
                a = x >> 8; b = x & 255; c = ((x >> 1) ^ (x >> 6)) & 255;
            }
            uint8_t residual = (x ^ (x >> 11) ^ (lane * 97u)) & 255;
            row[lane] = c;
            row[bpp + lane] = b;
            src[lane] = a - reference(kind, 0, c, 0);
            src[bpp + lane] = residual;
            wanted[lane] = a;
            wanted[bpp + lane] = residual + reference(kind, a, b, c);
        }
        check(src, row, wanted, 2 * bpp, bpp, kind);
    }
    printf("kind=%u bpp=%u exhaustive=%u two_pixel_rows=%u\n", kind, bpp, limit, limit / bpp);
}

static uint32_t state = 0xc8a74c31;
static uint32_t next(void) {
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static void random_rows(void) {
    enum { max_len = 8 * 193, space = max_len + 47 };
    uint8_t smem[space], rmem[space], source_copy[space], wanted[space];
    unsigned r = 0;
    for (unsigned bpp = 4; bpp <= 8; bpp += 4) for (unsigned kind = 3; kind <= 4; ++kind) {
        for (unsigned j = 0; j < 1250; ++j, ++r) {
            size_t len = bpp * (1 + next() % 193);
            unsigned sa = 1 + (next() % 16), ra = 1 + (next() % 16);
            uint8_t *src = smem + sa, *row = rmem + ra, *expected = wanted + ra;
            memset(smem, 0xa6, sizeof smem);
            memset(rmem, 0x5d, sizeof rmem);
            for (unsigned k = 0; k < len; ++k) {
                src[k] = next() >> 24;
                row[k] = j % 5 ? next() >> 24 : 0; // first row
            }
            memcpy(source_copy, smem, space);
            memcpy(wanted, rmem, space);
            for (unsigned k = 0; k < len; ++k)
                expected[k] = src[k] + reference(kind, k < bpp ? 0 : expected[k-bpp],
                                                  row[k], k < bpp ? 0 : row[k-bpp]);
            check(src, row, expected, len, bpp, kind);
            if (memcmp(smem, source_copy, space) || memcmp(rmem, wanted, space)) {
                fprintf(stderr, "modified source or destination canary on row %u\n", r);
                exit(1);
            }
        }
    }
    printf("random_rows=%u bpps=4,8 filters=3,4 row_max_pixels=193 alignments=16 immutable_source=yes destination_canaries=yes\n", r);
}

int main(void) {
    for (unsigned bpp = 4; bpp <= 8; bpp += 4) {
        exhaustive(4, bpp);
        exhaustive(3, bpp);
    }
    random_rows();
}
