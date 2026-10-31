/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FILTER_PLANES_H
#define VIVE_FILTER_PLANES_H
#include <stdbool.h>
#include <stdint.h>
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"

#ifndef VIVE_PLANE_ROWS_LOCAL
bool VIVE_PLANE_ROWS(uint64_t offset, uint64_t capacity, uint64_t width, uint64_t rows, uint64_t stride, uint64_t *valid);
#endif

static inline bool ff_vive_fits_plane(const AVBufferRef *buf, uintptr_t origin,
                                      size_t width, size_t rows, int stride)
{
    uint64_t valid;
    if (!buf || origin < (uintptr_t)buf->data)
        return false;
    return VIVE_PLANE_ROWS(origin - (uintptr_t)buf->data, buf->size, width, rows, (int64_t)stride, &valid) && valid;
}

/* AVFrame allows overlapping AVBufferRef views and either buffer array. */
static inline AVBufferRef *ff_vive_plane_owner(const AVFrame *f, unsigned plane,
                                               size_t width, size_t rows, int stride)
{
    uintptr_t origin = (uintptr_t)f->data[plane];
    AVBufferRef *first = av_frame_get_plane_buffer(f, plane);
    if (ff_vive_fits_plane(first, origin, width, rows, stride))
        return first;
    for (unsigned i = 0; i < AV_NUM_DATA_POINTERS + (unsigned)f->nb_extended_buf; i++) {
        AVBufferRef *buf = i < AV_NUM_DATA_POINTERS ? f->buf[i] : f->extended_buf[i - AV_NUM_DATA_POINTERS];
        if (buf != first && ff_vive_fits_plane(buf, origin, width, rows, stride))
            return buf;
    }
    return NULL;
}

/* For pointer-only filters, seek a whole original plane when their first view is too short. */
static inline AVBufferRef *ff_vive_image_plane_owner(const AVFrame *f, unsigned plane, int width, int height)
{
    const ptrdiff_t unit[4] = { 1, 1, 1, 1 };
    size_t rows[4];
    int bytes = av_image_get_linesize(f->format, width, plane);
    if (bytes < 0 || av_image_fill_plane_sizes(rows, f->format, height, unit) < 0)
        return NULL;
    if (!bytes && rows[plane])
        return ff_vive_plane_owner(f, plane, rows[plane], 1, 0);
    return ff_vive_plane_owner(f, plane, bytes, rows[plane], f->linesize[plane]);
}
#endif
