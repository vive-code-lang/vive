/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_H26X_PIXEL_PLANE_H
#define FF_VIVE_H26X_PIXEL_PLANE_H
#include <stddef.h>
#include <stdint.h>

typedef struct FFVivePixelPlane {
    uint8_t *data;
    size_t bytes;
    uint64_t origin;
} FFVivePixelPlane;

/* Coordinates and stride count samples. Anchor the byte view at the lowest
 * addressed row so bottom-up images retain their native coordinate system. */
static inline FFVivePixelPlane ff_vive_pixel_plane(uint8_t *samples, int width, int height,
                                                  ptrdiff_t stride, ptrdiff_t sample_bytes)
{
    const ptrdiff_t bottom = (height - 1) * stride;
    const ptrdiff_t first = bottom < 0 ? bottom : 0;
    const ptrdiff_t end = (bottom > 0 ? bottom : 0) + width;
    return (FFVivePixelPlane){ samples + first * sample_bytes, (end - first) * sample_bytes, -first };
}
#endif
