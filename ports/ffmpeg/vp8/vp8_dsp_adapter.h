/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "vp8_dsp.h"

/* FFmpeg's edge emulator supplies the tap support outside the visible image.
 * Expose precisely those source bytes, including when a plane's stride is negative. */
static void vive_vp8_mc(uint8_t *dst, ptrdiff_t ds, const uint8_t *src, ptrdiff_t ss,
                        int h, int x, int y, unsigned w, int linear)
{
    const int left = x && !linear ? 2 - (x & 1) : 0;
    const int top  = y && !linear ? 2 - (y & 1) : 0;
    const ptrdiff_t first = -top * ss, last = (h - 1 + top + !!y) * ss;
    const ptrdiff_t src_lo = FFMIN(first, last) - left;
    const size_t src_size = FFMAX(first, last) + w + left + !!x - src_lo;
    const ptrdiff_t last_dst = (h - 1) * ds, dst_lo = FFMIN(0, last_dst);
    const size_t dst_size = FFMAX(0, last_dst) + w - dst_lo;
    uint8_t horizontal[(16 + 5) * 16];
    uint64_t written;
    av_assert0(vive_vp8_motion(src + src_lo, src_size, horizontal, sizeof(horizontal),
                               dst + dst_lo, dst_size, -src_lo, ss, -dst_lo, ds,
                               w, h, x, y, linear, &written));
}

#define VIVE_VP8_MC(W, N, L)                                                       \
static void vive_vp8_ ## N ## W(uint8_t *d, ptrdiff_t ds, const uint8_t *s,        \
                                ptrdiff_t ss, int h, int x, int y)                 \
{ vive_vp8_mc(d, ds, s, ss, h, x, y, W, L); }
VIVE_VP8_MC(16, epel, 0)
VIVE_VP8_MC(8, epel, 0)
VIVE_VP8_MC(4, epel, 0)
VIVE_VP8_MC(16, bilinear, 1)
VIVE_VP8_MC(8, bilinear, 1)
VIVE_VP8_MC(4, bilinear, 1)
#undef VIVE_VP8_MC

static void vive_vp8_edge(uint8_t *dst, ptrdiff_t normal, ptrdiff_t along, int count,
                          int limit, int interior, int hev, int simple, int outer)
{
    const int radius = simple ? 2 : 4;
    const ptrdiff_t first = -radius * normal, last = (radius - 1) * normal;
    const ptrdiff_t end = (count - 1) * along;
    const ptrdiff_t lo = FFMIN(first, last) + FFMIN(0, end);
    const ptrdiff_t hi = FFMAX(first, last) + FFMAX(0, end);
    uint64_t written;
    av_assert0(vive_vp8_filter_edge(dst + lo, hi - lo + 1, -lo, normal, along, count,
                                    limit, interior, hev, simple, outer, &written));
}

#define VIVE_VP8_EDGES(D, NORMAL, ALONG, SUFFIX, OUTER)                            \
static void vive_vp8_ ## D ## 16y ## SUFFIX(uint8_t *d, ptrdiff_t s,               \
                                            int lim, int inner, int hev)           \
{ vive_vp8_edge(d, NORMAL, ALONG, 16, lim, inner, hev, 0, OUTER); }                \
static void vive_vp8_ ## D ## 8uv ## SUFFIX(uint8_t *u, uint8_t *v, ptrdiff_t s,   \
                                            int lim, int inner, int hev)           \
{                                                                                  \
    vive_vp8_edge(u, NORMAL, ALONG, 8, lim, inner, hev, 0, OUTER);                 \
    vive_vp8_edge(v, NORMAL, ALONG, 8, lim, inner, hev, 0, OUTER);                 \
}
VIVE_VP8_EDGES(v, s, 1, , 1)
VIVE_VP8_EDGES(h, 1, s, , 1)
VIVE_VP8_EDGES(v, s, 1, _inner, 0)
VIVE_VP8_EDGES(h, 1, s, _inner, 0)
#undef VIVE_VP8_EDGES
static void vive_vp8_v_simple(uint8_t *d, ptrdiff_t s, int lim)
{ vive_vp8_edge(d, s, 1, 16, lim, 0, 0, 1, 0); }
static void vive_vp8_h_simple(uint8_t *d, ptrdiff_t s, int lim)
{ vive_vp8_edge(d, 1, s, 16, lim, 0, 0, 1, 0); }

#if !HAVE_BIGENDIAN
static void vive_vp8_add(uint8_t *dst, int16_t *block, ptrdiff_t s, int dc)
{
    const ptrdiff_t last = 3 * s, lo = FFMIN(0, last);
    uint64_t written;
    av_assert0(vive_vp8_residual_add(dst + lo, FFMAX(0, last) - lo + 4,
                                    (uint8_t *)block, 32, -lo, s, dc, &written));
}

static void vive_vp8_idct(uint8_t *d, int16_t b[16], ptrdiff_t s)
{ vive_vp8_add(d, b, s, 0); }
static void vive_vp8_idct_dc(uint8_t *d, int16_t b[16], ptrdiff_t s)
{ vive_vp8_add(d, b, s, 1); }
static void vive_vp8_idct_dc4y(uint8_t *d, int16_t b[4][16], ptrdiff_t s)
{
    for (int i = 0; i < 4; i++)
        vive_vp8_add(d + i * 4, b[i], s, 1);
}
static void vive_vp8_idct_dc4uv(uint8_t *d, int16_t b[4][16], ptrdiff_t s)
{
    for (int i = 0; i < 4; i++)
        vive_vp8_add(d + (i & 1) * 4 + (i >> 1) * 4 * s, b[i], s, 1);
}
static void vive_vp8_wht(int16_t b[4][4][16], int16_t dc[16])
{
    uint64_t written;
    av_assert0(vive_vp8_scatter_dc((uint8_t *)b, 512, (uint8_t *)dc, 32, 0, &written));
}
static void vive_vp8_wht_dc(int16_t b[4][4][16], int16_t dc[16])
{
    uint64_t written;
    av_assert0(vive_vp8_scatter_dc((uint8_t *)b, 512, (uint8_t *)dc, 32, 1, &written));
}
#endif

static void vive_vp8_install(VP8DSPContext *dsp)
{
    static const vp8_mc_func epel[] = { vive_vp8_epel16, vive_vp8_epel8, vive_vp8_epel4 };
    static const vp8_mc_func bilinear[] = { vive_vp8_bilinear16, vive_vp8_bilinear8, vive_vp8_bilinear4 };
    for (int w = 0; w < 3; w++)
        for (int y = 0; y < 3; y++)
            for (int x = 0; x < 3; x++) {
                dsp->put_vp8_epel_pixels_tab[w][y][x] = epel[w];
                dsp->put_vp8_bilinear_pixels_tab[w][y][x] = bilinear[w];
            }
    dsp->vp8_v_loop_filter16y = vive_vp8_v16y;
    dsp->vp8_h_loop_filter16y = vive_vp8_h16y;
    dsp->vp8_v_loop_filter8uv = vive_vp8_v8uv;
    dsp->vp8_h_loop_filter8uv = vive_vp8_h8uv;
    dsp->vp8_v_loop_filter16y_inner = vive_vp8_v16y_inner;
    dsp->vp8_h_loop_filter16y_inner = vive_vp8_h16y_inner;
    dsp->vp8_v_loop_filter8uv_inner = vive_vp8_v8uv_inner;
    dsp->vp8_h_loop_filter8uv_inner = vive_vp8_h8uv_inner;
    dsp->vp8_v_loop_filter_simple = vive_vp8_v_simple;
    dsp->vp8_h_loop_filter_simple = vive_vp8_h_simple;
#if !HAVE_BIGENDIAN
    dsp->vp8_idct_add       = vive_vp8_idct;
    dsp->vp8_idct_dc_add    = vive_vp8_idct_dc;
    dsp->vp8_idct_dc_add4y  = vive_vp8_idct_dc4y;
    dsp->vp8_idct_dc_add4uv = vive_vp8_idct_dc4uv;
    dsp->vp8_luma_dc_wht    = vive_vp8_wht;
    dsp->vp8_luma_dc_wht_dc = vive_vp8_wht_dc;
#endif
}
