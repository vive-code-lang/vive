/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SWS_YUV_ORDERED_IO_H
#define VIVE_SWS_YUV_ORDERED_IO_H
#include <stdlib.h>
#include "swscale_plane_span.h"
#include <stdbool.h>
#include <stdint.h>

/* Retain the native objects when several logical planes address the same
 * bytes. Bounding spans are used only to select the ordered Surface worker. */
typedef struct ViveYuvAccessPlane {
    const uint8_t *data;
    int stride;
    size_t rows, width;
    uintptr_t first;
    size_t extent;
} ViveYuvAccessPlane;

typedef struct ViveYuvAccess {
    ViveYuvAccessPlane input[4], output[3];
} ViveYuvAccess;

static inline void vive_yuv_bind(ViveYuvAccessPlane *plane, const uint8_t *base, int stride,
                                 size_t rows, size_t width)
{
    VivePlaneSpan span = vive_plane_span(rows, stride, width);
    *plane = (ViveYuvAccessPlane){base, stride, rows, width, (uintptr_t)base + span.low, span.len};
}

static inline void vive_yuv_input(ViveYuvAccess *io, int p, const uint8_t *base,
                                  int stride, size_t rows, size_t width)
{
    vive_yuv_bind(&io->input[p], base, stride, rows, width);
}

static inline void vive_yuv_output(ViveYuvAccess *io, int p, uint8_t *base,
                                   int stride, size_t rows, size_t width)
{
    vive_yuv_bind(&io->output[p], base, stride, rows, width);
}

static inline bool vive_yuv_intersects(const ViveYuvAccessPlane *a, const ViveYuvAccessPlane *b)
{
    return a->extent && b->extent &&
           (a->first <= b->first ? b->first - a->first < a->extent : a->first - b->first < b->extent);
}

static inline bool vive_yuv_overlaps(const ViveYuvAccess *io)
{
    for (unsigned i = 0; i < 3; ++i) {
        const ViveYuvAccessPlane *out = &io->output[i];
        if (out->rows > 1 && (uint64_t)llabs((long long)out->stride) < out->width)
            return true;
        for (unsigned j = i + 1; j < 3; ++j)
            if (vive_yuv_intersects(out, &io->output[j])) return true;
        for (unsigned j = 0; j < 4; ++j)
            if (vive_yuv_intersects(out, &io->input[j])) return true;
    }
    return false;
}

bool ff_vive_yuv_read(uint64_t job, uint64_t p, uint64_t row, uint64_t at,
                      uint64_t bytes, uint64_t *value);
bool ff_vive_yuv_write(uint64_t job, uint64_t p, uint64_t row, uint64_t at,
                       uint64_t bytes, uint64_t value);

bool ff_vive_yuv_read(uint64_t job, uint64_t p, uint64_t row, uint64_t at,
                      uint64_t bytes, uint64_t *value)
{
    if (p >= 4 || bytes > 8) return false;
    const ViveYuvAccessPlane *plane = &((const ViveYuvAccess *)(uintptr_t)job)->input[p];
    if (row >= plane->rows || at > plane->width || bytes > plane->width - at) return false;
    const uint8_t *data = plane->data + (ptrdiff_t)row * plane->stride + at;
    uint64_t result = 0;
    for (unsigned i = 0; i < bytes; ++i) result |= (uint64_t)data[i] << (8 * i);
    *value = result;
    return true;
}

bool ff_vive_yuv_write(uint64_t job, uint64_t p, uint64_t row, uint64_t at,
                       uint64_t bytes, uint64_t value)
{
    if (p >= 3 || bytes > 8) return false;
    const ViveYuvAccessPlane *plane = &((const ViveYuvAccess *)(uintptr_t)job)->output[p];
    if (row >= plane->rows || at > plane->width || bytes > plane->width - at) return false;
    uint8_t *data = (uint8_t *)plane->data + (ptrdiff_t)row * plane->stride + at;
    for (unsigned i = 0; i < bytes; ++i) data[i] = (uint8_t)(value >> (8 * i));
    return true;
}
#endif
