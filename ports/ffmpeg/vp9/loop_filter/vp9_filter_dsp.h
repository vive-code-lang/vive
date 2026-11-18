/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_loop_filter.h"
#include <string.h>

static void vp9_filter_pixels(uint8_t *dst, ptrdiff_t pitch, int edge, int interior, int high,
                              unsigned bpp, unsigned direction, unsigned kernel)
{
    const ptrdiff_t bytes = 1 + (bpp > 8), along = direction ? bytes : pitch, normal = direction ? pitch : bytes;
    const unsigned radius = (kernel == 2 || kernel == 3) ? 8 : 4, lanes = kernel >= 3 ? 16 : 8;
    const ptrdiff_t first = -(ptrdiff_t)radius * normal, last = (radius - 1) * normal;
    const ptrdiff_t run = (lanes - 1) * along;
    const ptrdiff_t low = FFMIN(first, last) + FFMIN(0, run), end = FFMAX(first, last) + FFMAX(0, run) + bytes;
    uint8_t line[32];
    av_assert0(vive_vp9_filter_pixels(dst + low, end - low, line, sizeof(line), -low, normal, along,
                                     bpp, HAVE_BIGENDIAN, kernel, edge, interior, high));
}

typedef void (*VP9EdgeFilter)(uint8_t *, ptrdiff_t, int, int, int);
#define VP9_EDGE(depth, dir, kind) \
    static void vp9_edge_##depth##_##dir##_##kind(uint8_t *dst, ptrdiff_t stride, int e, int i, int h) \
    { vp9_filter_pixels(dst, stride, e, i, h, depth, dir, kind); }
#define VP9_EDGE_DIRECTION(depth, k) VP9_EDGE(depth, 0, k) VP9_EDGE(depth, 1, k)
#define VP9_EDGE_SET(depth) \
    VP9_EDGE_DIRECTION(depth, 0) VP9_EDGE_DIRECTION(depth, 1) VP9_EDGE_DIRECTION(depth, 2) VP9_EDGE_DIRECTION(depth, 3) \
    VP9_EDGE_DIRECTION(depth, 4) VP9_EDGE_DIRECTION(depth, 5) VP9_EDGE_DIRECTION(depth, 6) VP9_EDGE_DIRECTION(depth, 7)
VP9_EDGE_SET(8) VP9_EDGE_SET(10) VP9_EDGE_SET(12)
#undef VP9_EDGE_SET
#undef VP9_EDGE_DIRECTION
#undef VP9_EDGE

#define VP9_EDGE_PAIR(d, k) { vp9_edge_##d##_0_##k, vp9_edge_##d##_1_##k }
#define VP9_EDGE_TABLE(d) { VP9_EDGE_PAIR(d, 0), VP9_EDGE_PAIR(d, 1), VP9_EDGE_PAIR(d, 2), VP9_EDGE_PAIR(d, 3), \
                            VP9_EDGE_PAIR(d, 4), VP9_EDGE_PAIR(d, 5), VP9_EDGE_PAIR(d, 6), VP9_EDGE_PAIR(d, 7) }
static void vp9_install_loop_filters(VP9DSPContext *dsp, int bpp)
{
    static const VP9EdgeFilter tables[][8][2] = { VP9_EDGE_TABLE(8), VP9_EDGE_TABLE(10), VP9_EDGE_TABLE(12) };
    const VP9EdgeFilter (*f)[2] = tables[(bpp - 8) / 2];
    memcpy(dsp->loop_filter_8, f, sizeof(dsp->loop_filter_8));
    memcpy(dsp->loop_filter_16, f[3], sizeof(dsp->loop_filter_16));
    memcpy(dsp->loop_filter_mix2, f + 4, sizeof(dsp->loop_filter_mix2));
}
#undef VP9_EDGE_PAIR
#undef VP9_EDGE_TABLE
