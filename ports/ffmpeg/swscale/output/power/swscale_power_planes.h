/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_power_planes.h>

static void swso_power_plane(const int16_t **rows, const int16_t *weights, int taps, const uint8_t *dither,
                             uint8_t *dst, int width, int bits, int big, int single, int phase)
{
    const int bytes = bits == 8 ? 1 : bits == 32 ? 4 : 2;
    const size_t group = 16 / bytes;
    uintptr_t address = (uintptr_t)dst;
    size_t before = address & 15, prefix = -address & (group - 1);
    size_t vector_end = width <= prefix ? prefix : prefix + ((size_t)width - prefix) / group * group;
    size_t length = swso_row_pixels(dst, FFMAX(prefix, width), bytes) * bytes;
    /* Direct callback callers lend FFmpeg its aligned private row. An image
     * starts at the raw or AVFrame envelope if it has fewer leading bytes. */
    if (ff_vive_sws_output_window) {
        for (int p = 0; p < 4; p++) {
            SwsoPlane region = ff_vive_sws_output_window->plane[p];
            if (address >= region.first && address < region.end) {
                before = FFMIN(before, address - region.first);
                break;
            }
        }
    }
    av_assert0(vive_sws_power_plane((uintptr_t)rows, (const uint8_t *)weights, taps * sizeof(*weights),
                                    dither, bits == 8 ? 8 : 0, dst - before, before + length,
                                    width, prefix, vector_end, bits, single, before, (address + prefix * bytes) & 15,
                                    bits == 32 ? (((uintptr_t)rows[0] + prefix * 4) & 15) / 4 : 0,
                                    big, HAVE_BIGENDIAN, phase));
}

#define SWSO_POWER_PLANE(B,E) \
static void swso_ppc_one_##B##_##E(const int16_t *s, uint8_t *d, int w, const uint8_t *t, int p) \
{ swso_power_plane(&s, NULL, 0, t, d, w, B, E, 1, p); } \
static void swso_ppc_many_##B##_##E(const int16_t *f, int n, const int16_t **s, uint8_t *d, \
                                      int w, const uint8_t *t, int p) \
{ swso_power_plane(s, f, n, t, d, w, B, E, 0, p); }
#define SWSO_POWER_DEPTH(B) SWSO_POWER_PLANE(B,0) SWSO_POWER_PLANE(B,1)
SWSO_POWER_DEPTH(8)
SWSO_POWER_DEPTH(9)
SWSO_POWER_DEPTH(10)
SWSO_POWER_DEPTH(12)
SWSO_POWER_DEPTH(14)
SWSO_POWER_DEPTH(16)
SWSO_POWER_DEPTH(32)
#undef SWSO_POWER_DEPTH
#undef SWSO_POWER_PLANE

static void swso_bind_power_planes(SwsInternal *c, yuv2planar1_fn one, yuv2planarX_fn many)
{
    const int big = !!isBE(c->opts.dst_format);
#define SWSO_MATCH(B) case B: \
    if (one != c->yuv2plane1) c->yuv2plane1 = big ? swso_ppc_one_##B##_1 : swso_ppc_one_##B##_0; \
    if (many != c->yuv2planeX) c->yuv2planeX = big ? swso_ppc_many_##B##_1 : swso_ppc_many_##B##_0; \
    break
    if (c->opts.dst_format == AV_PIX_FMT_GRAYF32LE || c->opts.dst_format == AV_PIX_FMT_GRAYF32BE) {
        if (one != c->yuv2plane1)
            c->yuv2plane1 = big ? swso_ppc_one_32_1 : swso_ppc_one_32_0;
        return;
    }
    switch (c->dstBpc) {
    SWSO_MATCH(8);
    SWSO_MATCH(9);
    SWSO_MATCH(10);
    SWSO_MATCH(12);
    SWSO_MATCH(14);
    SWSO_MATCH(16);
    }
#undef SWSO_MATCH
}

static void swso_power_yuv(SwsInternal *c, SwsOutYuvRows r, uint8_t *dst, int width)
{
    const void *l[MAX_FILTER_SIZE], *u[MAX_FILTER_SIZE], *v[MAX_FILTER_SIZE];
    const int nl = r.mode ? r.mode : r.ln, nc = r.mode ? 2 : r.cn;
    const int16_t *const *sy = r.l, *const *su = r.u, *const *sv = r.v;
    for (int i = 0; i < nl; i++) l[i] = (const void *)((uintptr_t)sy[i] & ~(uintptr_t)15);
    for (int i = 0; i < nc; i++) {
        u[i] = (const void *)((uintptr_t)su[i] & ~(uintptr_t)15);
        v[i] = (const void *)((uintptr_t)sv[i] & ~(uintptr_t)15);
    }
    dst = swso_power_store_origin(dst);
    const size_t pairs = swso_row_pixels(dst, FFALIGN(width, 16) / 2, 4);
    int order = c->opts.dst_format == AV_PIX_FMT_YUYV422 ? SWOY_ORDER(0, 1, 3, 2) :
                c->opts.dst_format == AV_PIX_FMT_YVYU422 ? SWOY_ORDER(0, 3, 1, 2) : SWOY_ORDER(1, 0, 2, 3);
    av_assert0(vive_sws_power_yuv_422((uintptr_t)l, (uintptr_t)u, (uintptr_t)v, SWOY_LW(r), SWOY_CW(r),
                                      dst, pairs * 4, pairs, r.mode, r.yp, r.cp, order));
}

static void swso_power_yuv1(SWOY_1_ARGS)
{ swso_power_yuv(c, SWOY_1(lr, ur, vr, NULL, cp), dst, width); }
static void swso_power_yuv2(SWOY_2_ARGS)
{ swso_power_yuv(c, SWOY_2(lr, ur, vr, (const int16_t *const *)NULL, yp, cp), dst, width); }
static void swso_power_yuvX(SWOY_X_ARGS)
{ swso_power_yuv(c, SWOY_X(lr, ur, vr, NULL, lw, cw, ln, cn), dst, width); }

static void swso_bind_power_yuv(SwsInternal *c, yuv2packed1_fn one, yuv2packed2_fn two, yuv2packedX_fn many)
{
    switch (c->opts.dst_format) {
    case AV_PIX_FMT_YUYV422: case AV_PIX_FMT_YVYU422: case AV_PIX_FMT_UYVY422:
        if (one != c->yuv2packed1) c->yuv2packed1 = swso_power_yuv1;
        if (two != c->yuv2packed2) c->yuv2packed2 = swso_power_yuv2;
        if (many != c->yuv2packedX) c->yuv2packedX = swso_power_yuvX;
        break;
    default: break;
    }
}
