/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_SIMPLE_IDCT_LOCAL
#include VIVE_SIMPLE_IDCT_LOCAL
#else
#include "simple_idct_vive.h"
#endif

typedef struct FFViveIDCTPlane {
    uint8_t *base;
    size_t bytes, first;
} FFViveIDCTPlane;

static FFViveIDCTPlane simple_plane(uint8_t *dst, ptrdiff_t stride, int width_bytes, int height)
{
    ptrdiff_t last = (height - 1) * stride;
    size_t first = last < 0 ? (size_t)-last : 0;
    return (FFViveIDCTPlane){dst - first, (last < 0 ? -last : last) + width_bytes, first};
}

static void simple_samples(uint8_t *dst, ptrdiff_t stride, int16_t *block,
                           int depth, int wide, int action)
{
    uint8_t rows[256];
    int pixel_bytes = depth > 8 ? 2 : 1;
    /* The template divides its byte pitch by the unsigned sizeof(pixel). */
    stride = (ptrdiff_t)((size_t)stride & ~(size_t)(pixel_bytes - 1));
    FFViveIDCTPlane p = simple_plane(dst, stride, 8 * pixel_bytes, 8);
    vive_idct_simple((uint8_t *)block, wide ? 256 : 128, rows, sizeof(rows), p.base, p.bytes,
                     p.first, stride, action, depth, wide, 0, 0, HAVE_BIGENDIAN);
}

#define SIMPLE_IDCT(D) \
void ff_simple_idct_int16_##D##bit(int16_t *block) \
{ \
    uint8_t rows[256]; \
    vive_idct_simple((uint8_t *)block, 128, rows, sizeof(rows), NULL, 0, \
                     0, 0, 0, D, 0, 0, 0, HAVE_BIGENDIAN); \
} \
void ff_simple_idct_put_int16_##D##bit(uint8_t *dst, ptrdiff_t stride, int16_t *block) \
{ simple_samples(dst, stride, block, D, 0, 1); } \
void ff_simple_idct_add_int16_##D##bit(uint8_t *dst, ptrdiff_t stride, int16_t *block) \
{ simple_samples(dst, stride, block, D, 0, 2); }

SIMPLE_IDCT(8)
SIMPLE_IDCT(10)
SIMPLE_IDCT(12)
#undef SIMPLE_IDCT

void ff_simple_idct_put_int32_10bit(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{ simple_samples(dst, stride, block, 10, 1, 1); }

#define SIMPLE_COMPACT(name, width, height, field) \
void name(uint8_t *dst, ptrdiff_t stride, int16_t *block) \
{ \
    FFViveIDCTPlane p = simple_plane(dst, stride, width, height); \
    vive_idct_compact((uint8_t *)block, 128, p.base, p.bytes, p.first, stride, \
                      width, height, field, HAVE_BIGENDIAN); \
}
SIMPLE_COMPACT(ff_simple_idct248_put, 8, 8, 1)
SIMPLE_COMPACT(ff_simple_idct84_add, 8, 4, 0)
SIMPLE_COMPACT(ff_simple_idct48_add, 4, 8, 0)
SIMPLE_COMPACT(ff_simple_idct44_add, 4, 4, 0)
#undef SIMPLE_COMPACT
