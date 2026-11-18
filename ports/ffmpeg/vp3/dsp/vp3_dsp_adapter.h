/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* VP3 DSP, Copyright (C) 2004 The FFmpeg project. */
#ifdef VIVE_VP3_DSP_LOCAL
#include VIVE_VP3_DSP_LOCAL
#else
#include "vp3_dsp_vive.h"
#endif

static void vp3_transform(uint8_t *dst, ptrdiff_t stride, int16_t *block, unsigned mode)
{
    ptrdiff_t end = 7 * stride, lo = FFMIN(0, end);
    av_assert0(vive_vp3_idct(dst + lo, FFABS(end) + 8, -lo, stride,
                            (uint8_t *)block, 64 * sizeof(*block), mode, HAVE_BIGENDIAN));
}

static void vp3_put(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    vp3_transform(dst, stride, block, 0);
}

static void vp3_add(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    vp3_transform(dst, stride, block, 1);
}

void ff_vp3dsp_idct10_put(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    vp3_transform(dst, stride, block, 2);
}

void ff_vp3dsp_idct10_add(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    vp3_transform(dst, stride, block, 3);
}

static void vp3_dc_add(uint8_t *dst, ptrdiff_t stride, int16_t *block)
{
    vp3_transform(dst, stride, block, 4);
}

static void vp3_edge(uint8_t *p, ptrdiff_t across, ptrdiff_t along, int n, int *bounds)
{
    ptrdiff_t end = (n - 1) * along;
    ptrdiff_t lo = FFMIN(-2 * across, across) + FFMIN(0, end);
    ptrdiff_t hi = FFMAX(-2 * across, across) + FFMAX(0, end);
    av_assert0(vive_vp3_filter(p + lo, hi - lo + 1, (const uint8_t *)(bounds - 127),
                              256 * sizeof(*bounds), -lo, across, along, n, HAVE_BIGENDIAN));
}

static void vp3_v8(uint8_t *p, ptrdiff_t stride, int *bounds) { vp3_edge(p, stride, 1, 8, bounds); }
static void vp3_h8(uint8_t *p, ptrdiff_t stride, int *bounds) { vp3_edge(p, 1, stride, 8, bounds); }
void ff_vp3dsp_v_loop_filter_12(uint8_t *p, ptrdiff_t stride, int *bounds) { vp3_edge(p, stride, 1, 12, bounds); }
void ff_vp3dsp_h_loop_filter_12(uint8_t *p, ptrdiff_t stride, int *bounds) { vp3_edge(p, 1, stride, 12, bounds); }

static void vp3_average(uint8_t *dst, const uint8_t *a, const uint8_t *b, ptrdiff_t stride, int h)
{
    if (h <= 0) return;
    ptrdiff_t end = (h - 1) * stride, lo = FFMIN(0, end);
    size_t len = FFABS(end) + 8;
    av_assert0(vive_vp3_average(dst + lo, len, a + lo, len, b + lo, len, -lo, stride, h));
}

void ff_vp3dsp_init(VP3DSPContext *c)
{
    c->put_no_rnd_pixels_l2 = vp3_average;
    c->idct_put = vp3_put;
    c->idct_add = vp3_add;
    c->idct_dc_add = vp3_dc_add;
    c->v_loop_filter = c->v_loop_filter_unaligned = vp3_v8;
    c->h_loop_filter = c->h_loop_filter_unaligned = vp3_h8;
}

void ff_vp3dsp_set_bounding_values(int *bounds, int limit)
{
    const unsigned lanes = ARCH_X86 ? 4 : 2;
    av_assert0(limit < 128U);
    av_assert0(vive_vp3_bounds((uint8_t *)bounds, (256 + lanes) * sizeof(*bounds), limit,
                              ARCH_X86 ? 0x00020002 : 0x02020202, lanes, HAVE_BIGENDIAN));
}
