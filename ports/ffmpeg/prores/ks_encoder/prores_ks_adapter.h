/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PRORES_KS_ADAPTER_H
#define VIVE_PRORES_KS_ADAPTER_H
#include "prores_ks_vive.h"

static int ks_color_plane(ProresContext *ctx, const int16_t *blocks, int count,
                          const int16_t *matrix, uint8_t *output, size_t room, int *error)
{
    uint64_t bits, loss;
    if (!vive_prores_ks_coefficients((const uint8_t *)blocks, count * 64 * sizeof(*blocks),
                                     ctx->scantable, 64, (const uint8_t *)matrix, 64 * sizeof(*matrix),
                                     output, room, count, HAVE_BIGENDIAN, !!output, &bits, &loss))
        return AVERROR_INVALIDDATA;
    if (error)
        *error += loss;
    return bits;
}

enum KSAlphaMode { KS_ALPHA_ESTIMATE, KS_ALPHA_WRITE, KS_ALPHA_SIZE };

static int ks_alpha_bits(ProresContext *ctx, const uint16_t *samples, int mbs,
                         uint8_t *output, size_t room, enum KSAlphaMode mode)
{
    uint64_t bits;
    int count = mbs * 256;
    if (!vive_prores_ks_alpha_plane((const uint8_t *)samples, count * sizeof(*samples),
                                    output, room, count, ctx->alpha_bits, HAVE_BIGENDIAN, mode, &bits))
        return AVERROR_INVALIDDATA;
    return bits;
}

static int ks_alpha_rows(const uint16_t *src, ptrdiff_t stride, int x, int y, int w, int h,
                         uint16_t *blocks, int mbs, int depth)
{
    int slice_width = mbs * 16;
    int columns = FFMIN(w - x, slice_width), rows = FFMIN(h - y, 16);
    if (columns <= 0 || rows <= 0)
        return AVERROR_INVALIDDATA;
    ptrdiff_t last = (rows - 1) * stride;
    const uint8_t *low = (const uint8_t *)src + FFMIN(last, 0);
    size_t span = FFABS(last) + columns * sizeof(*src);
    return vive_prores_ks_alpha_rows(low, span, (uint8_t *)blocks, mbs * 256 * sizeof(*blocks),
                                    (const uint8_t *)src - low, stride, columns, rows,
                                    slice_width, depth, HAVE_BIGENDIAN) ? 0 : AVERROR_INVALIDDATA;
}
#endif
