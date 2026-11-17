/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vp9_pixel_dsp.h"

static void vp9_subpel(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,
                       unsigned width, unsigned height, unsigned depth, unsigned kind, unsigned average,
                       unsigned mx, unsigned my, unsigned dx, unsigned dy)
{
    const ptrdiff_t bytes = 1 + (depth > 8);
    const int fx = mx || (width > 1 && (dx & 15)), fy = my || (height > 1 && (dy & 15));
    const int x = ((width - 1) * dx + mx) >> 4, y = ((height - 1) * dy + my) >> 4;
    const int before = kind == FILTER_BILINEAR ? 0 : 3, after = kind == FILTER_BILINEAR ? 1 : 4;
    const ptrdiff_t r0 = -(ptrdiff_t)(fy * before) * ss, rn = (y + fy * after) * ss;
    const ptrdiff_t low = FFMIN(r0, rn) - fx * before * bytes, high = FFMAX(r0, rn) + (x + fx * after + 1) * bytes;
    const ptrdiff_t last_out = (height - 1) * ds, out0 = FFMIN(0, last_out);
    uint8_t ring[2 * 16 * 64];
    av_assert0(vive_vp9_subpel_plane(src + low, high - low, (const uint8_t *)ff_vp9_subpel_filters,
               sizeof(ff_vp9_subpel_filters), dst + out0, FFMAX(0, last_out) - out0 + width * bytes,
               ring, sizeof(ring), -low, ss, -out0, ds, width, height, depth, HAVE_BIGENDIAN, kind, average,
               mx, my, dx, dy));
}

#define VP9_MC_VARIANT(b, w, t, a, x, y) \
static void vp9_mc_##b##_##w##_##t##_##a##_##x##y(uint8_t *d, ptrdiff_t ds, const uint8_t *s, ptrdiff_t ss, int h, int mx, int my) \
{ vp9_subpel(d, ds, s, ss, w, h, b, t, a, x ? mx : 0, y ? my : 0, 16, 16); }
#define VP9_MC_SET(b, w, t, a) \
    VP9_MC_VARIANT(b, w, t, a, 0, 0) VP9_MC_VARIANT(b, w, t, a, 0, 1) \
    VP9_MC_VARIANT(b, w, t, a, 1, 0) VP9_MC_VARIANT(b, w, t, a, 1, 1) \
static void vp9_smc_##b##_##w##_##t##_##a(uint8_t *d, ptrdiff_t ds, const uint8_t *s, ptrdiff_t ss, int h, int mx, int my, int dx, int dy) \
{ vp9_subpel(d, ds, s, ss, w, h, b, t, a, mx, my, dx, dy); }
#define VP9_MC_TYPE(b, w, t) VP9_MC_SET(b, w, t, 0) VP9_MC_SET(b, w, t, 1)
#define VP9_MC_WIDTH(b, w) VP9_MC_TYPE(b, w, 0) VP9_MC_TYPE(b, w, 1) VP9_MC_TYPE(b, w, 2) VP9_MC_TYPE(b, w, 3)
#define VP9_MC_DEPTH(b) VP9_MC_WIDTH(b, 64) VP9_MC_WIDTH(b, 32) VP9_MC_WIDTH(b, 16) VP9_MC_WIDTH(b, 8) VP9_MC_WIDTH(b, 4)
VP9_MC_DEPTH(8) VP9_MC_DEPTH(10) VP9_MC_DEPTH(12)
#undef VP9_MC_DEPTH
#undef VP9_MC_WIDTH
#undef VP9_MC_TYPE
#undef VP9_MC_SET
#undef VP9_MC_VARIANT

typedef struct VP9SubpelFunctions {
    vp9_mc_func fixed[2][2];
    vp9_scaled_mc_func scaled;
} VP9SubpelFunctions;
#define VP9_MC_PLAN(b, w, t, a) { { \
    { vp9_mc_##b##_##w##_##t##_##a##_00, vp9_mc_##b##_##w##_##t##_##a##_01 }, \
    { vp9_mc_##b##_##w##_##t##_##a##_10, vp9_mc_##b##_##w##_##t##_##a##_11 } }, vp9_smc_##b##_##w##_##t##_##a }
#define VP9_MC_TYPE(b, w, t) { VP9_MC_PLAN(b, w, t, 0), VP9_MC_PLAN(b, w, t, 1) }
#define VP9_MC_WIDTH(b, w) { VP9_MC_TYPE(b, w, 0), VP9_MC_TYPE(b, w, 1), VP9_MC_TYPE(b, w, 2), VP9_MC_TYPE(b, w, 3) }
#define VP9_MC_DEPTH(b) { VP9_MC_WIDTH(b, 64), VP9_MC_WIDTH(b, 32), VP9_MC_WIDTH(b, 16), VP9_MC_WIDTH(b, 8), VP9_MC_WIDTH(b, 4) }
static void vp9_install_subpel(VP9DSPContext *dsp, int bpp)
{
    static const VP9SubpelFunctions sets[3][5][4][2] = { VP9_MC_DEPTH(8), VP9_MC_DEPTH(10), VP9_MC_DEPTH(12) };
    for (unsigned w = 0; w < 5; w++) for (unsigned t = 0; t < 4; t++) for (unsigned a = 0; a < 2; a++) {
        const VP9SubpelFunctions *f = &sets[(bpp - 8) / 2][w][t][a];
        memcpy(dsp->mc[w][t][a], f->fixed, sizeof(f->fixed));
        dsp->smc[w][t][a] = f->scaled;
    }
}
#undef VP9_MC_PLAN
#undef VP9_MC_TYPE
#undef VP9_MC_WIDTH
#undef VP9_MC_DEPTH
