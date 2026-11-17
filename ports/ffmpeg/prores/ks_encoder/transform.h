/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_TRANSFORM_H
#define VIVE_PRORES_KS_TRANSFORM_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool vive_prores_ks_blocks(const uint8_t *, size_t, uint8_t *, size_t,
                           uint64_t, uint64_t, uint64_t, uint64_t,
                           uint64_t, uint64_t, uint64_t, uint64_t);

static int ks_color_blocks(const uint16_t *src, ptrdiff_t stride, int x, int y,
                           int width, int height, int16_t *blocks,
                           int macroblocks, int blocks_per_mb, int chroma)
{
    int cols = FFMAX(0, FFMIN(width - x, macroblocks * blocks_per_mb * 4));
    int rows = FFMAX(0, FFMIN(height - y, 16));
    const uint8_t *top = (const uint8_t *)src;
    ptrdiff_t last = cols && rows ? (rows - 1) * stride : 0;
    size_t origin = last < 0 ? -last : 0;
    size_t span = rows ? FFABS(last) + cols * sizeof(*src) : 0;
    return vive_prores_ks_blocks(top - origin, span, (uint8_t *)blocks,
                                 macroblocks * blocks_per_mb * 64 * sizeof(*blocks),
                                 origin, stride, cols, rows, macroblocks, blocks_per_mb,
                                 chroma, HAVE_BIGENDIAN) ? 0 : AVERROR_INVALIDDATA;
}
#endif
