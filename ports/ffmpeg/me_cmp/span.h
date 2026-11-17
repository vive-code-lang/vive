/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_ME_SPAN_H
#define VIVE_FFMPEG_ME_SPAN_H
#include <stddef.h>
#include <stdint.h>

typedef struct MePixelSpan {
    const uint8_t *data;
    size_t bytes, origin;
} MePixelSpan;

static inline MePixelSpan me_pixel_span(const uint8_t *first, ptrdiff_t stride, int width, int height)
{
    ptrdiff_t last = (height - 1) * stride;
    ptrdiff_t low = last < 0 ? last : 0;
    return (MePixelSpan){first + low, (last < 0 ? -last : last) + width, -low};
}

#define ME_CMP_ARGS MPVEncContext *ctx, const uint8_t *a, const uint8_t *b, ptrdiff_t stride, int h
#endif
