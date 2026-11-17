/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <ffmpeg_plane_span.h>
#ifdef VIVE_PIXBLOCK_LOCAL
#include VIVE_PIXBLOCK_LOCAL
#else
#include "pixblock_vive.h"
#endif

static inline void pixblock_read(int16_t *restrict block, const uint8_t *pixels,
                                 ptrdiff_t pitch, unsigned wide)
{
    VivePlaneSpan s = vive_plane_span(8, pitch, 8U << wide);
    vive_pixblock_get(pixels + s.low, s.len, (uint8_t *)block, 64 * sizeof(*block),
                      -s.low, pitch, wide, HAVE_BIGENDIAN);
}

static void pixblock_get8(int16_t *restrict block, const uint8_t *pixels, ptrdiff_t pitch)
{
    pixblock_read(block, pixels, pitch, 0);
}

static void pixblock_get16(int16_t *restrict block, const uint8_t *pixels, ptrdiff_t pitch)
{
    pixblock_read(block, pixels, pitch, 1);
}

static void pixblock_diff(int16_t *restrict block, const uint8_t *left,
                          const uint8_t *right, ptrdiff_t pitch)
{
    VivePlaneSpan s = vive_plane_span(8, pitch, 8);
    vive_pixblock_diff(left + s.low, s.len, right + s.low, s.len,
                       (uint8_t *)block, 64 * sizeof(*block), -s.low, pitch, HAVE_BIGENDIAN);
}

av_cold void ff_pixblockdsp_init(PixblockDSPContext *c, int depth)
{
    uint64_t wide;
    vive_pixblock_wide(depth, &wide);
    c->get_pixels = c->get_pixels_unaligned = wide ? pixblock_get16 : pixblock_get8;
    c->diff_pixels = c->diff_pixels_unaligned = pixblock_diff;
}
