/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_PICTURE_PLANE_H
#define VIVE_PICTURE_PLANE_H
#include <stddef.h>
#include <stdint.h>
/* FFmpeg's data pointer names the first displayed row, including bottom-up images. */
typedef struct { uint8_t *base; size_t bytes, origin; ptrdiff_t stride; } VPicturePlane;
static inline VPicturePlane vpic_plane(const AVFrame *image, unsigned plane, size_t visible_row, int rows)
{
    const ptrdiff_t stride = image->linesize[plane];
    const ptrdiff_t last = (rows - 1) * stride;
    const size_t origin = last < 0 ? (size_t)-last : 0;
    return (VPicturePlane){ image->data[plane] - origin, (last < 0 ? origin : (size_t)last) + visible_row,
                            origin, stride };
}
#endif
