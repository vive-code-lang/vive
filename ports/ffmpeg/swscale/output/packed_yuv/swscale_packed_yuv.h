/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_packed_yuv.h>

/* FFmpeg lends either one line, two interpolated lines, or a filter with
 * an array of live rows. Only the checked worker reads the samples. */
typedef struct SwsOutYuvRows {
    const void *l, *u, *v, *a;
    const int16_t *lw, *cw;
    int ln, cn, mode, yp, cp;
} SwsOutYuvRows;

#define SWOY_X_ARGS SwsInternal *c, const int16_t *lw, const int16_t **lr, int ln, \
    const int16_t *cw, const int16_t **ur, const int16_t **vr, int cn, const int16_t **ar, \
    uint8_t *dst, int width, int row
#define SWOY_2_ARGS SwsInternal *c, const int16_t *lr[2], const int16_t *ur[2], \
    const int16_t *vr[2], const int16_t *ar[2], uint8_t *dst, int width, int yp, int cp, int row
#define SWOY_1_ARGS SwsInternal *c, const int16_t *lr, const int16_t *ur[2], \
    const int16_t *vr[2], const int16_t *ar, uint8_t *dst, int width, int cp, int row

#define SWOY_X(L, U, V, A, LW, CW, LN, CN) \
    ((SwsOutYuvRows){L, U, V, A, LW, CW, LN, CN, 0, 0, 0})
#define SWOY_2(L, U, V, A, YP, CP) \
    ((SwsOutYuvRows){.l=(L), .u=(U), .v=(V), .a=(A) && (A)[0] && (A)[1] ? (A) : NULL, \
                     .mode=2, .yp=(YP), .cp=(CP)})
#define SWOY_1(L, U, V, A, CP) \
    ((SwsOutYuvRows){.l=(const void *const []){L}, .u=(U), .v=(V), \
                     .a=(A) ? (const void *const []){A} : NULL, .mode=1, .cp=(CP)})
#define SWOY_LW(s) (const uint8_t *)(s).lw, (size_t)(s).ln * sizeof(int16_t)
#define SWOY_CW(s) (const uint8_t *)(s).cw, (size_t)(s).cn * sizeof(int16_t)
#define SWOY_ORDER(y, u, v, last) ((y) | ((u) << 4) | ((v) << 8) | ((last) << 12))

static void swoy_pair(SwsOutYuvRows s, uint8_t *dst, int width, int bits, int order)
{
    size_t count = ((size_t)width + 1) / 2;
    av_assert0(vive_sws_yuv_pair((uintptr_t)s.l, (uintptr_t)s.u, (uintptr_t)s.v,
                                SWOY_LW(s), SWOY_CW(s), dst, count * (bits == 8 ? 4 : 8),
                                width, s.mode, s.yp, s.cp, bits, order, HAVE_BIGENDIAN));
}

static void swoy_full(SwsOutYuvRows s, uint8_t *dst, int width, int bits, int stride,
                      int order, int left, int big)
{
    av_assert0(vive_sws_yuv_full((uintptr_t)s.l, (uintptr_t)s.u, (uintptr_t)s.v, (uintptr_t)s.a,
                                SWOY_LW(s), SWOY_CW(s), dst, (size_t)width * stride,
                                width, s.mode, s.yp, s.cp, bits, stride, order, left, big, HAVE_BIGENDIAN));
}

static void swoy_ya(SwsOutYuvRows s, void *dst, int width, int bits, int big)
{
    av_assert0(vive_sws_yuv_gray_alpha((uintptr_t)s.l, (uintptr_t)s.a, SWOY_LW(s),
                                      dst, (size_t)width * (bits / 4), width, s.mode,
                                      s.yp, bits, big, HAVE_BIGENDIAN));
}

static void swoy_mono(SwsOutYuvRows s, uint8_t *dst, int width, SwsInternal *c, int row, int invert)
{
    size_t pairs = ((size_t)width + 1) & ~(size_t)1;
    int diffuse = c->opts.dither == SWS_DITHER_ED;
    size_t error_bytes = !s.mode || diffuse ? (pairs + 2) * sizeof(int) : 0;
    av_assert0(vive_sws_yuv_packed_mono((uintptr_t)s.l, SWOY_LW(s), ff_dither_8x8_220[row & 7], 8,
                                dst, ((size_t)width + 7) / 8, (uint8_t *)c->dither_error[0], error_bytes,
                                width, s.mode, s.yp, diffuse, invert, HAVE_BIGENDIAN));
}

#define SWOY_FILTER(name, worker, ...) \
    static void name##_X_c(SWOY_X_ARGS) \
    { worker(SWOY_X(lr, ur, vr, ar, lw, cw, ln, cn), dst, width, __VA_ARGS__); }
#define SWOY_THREE(name, alpha, worker, ...) \
    SWOY_FILTER(name, worker, __VA_ARGS__) \
    static void name##_2_c(SWOY_2_ARGS) \
    { worker(SWOY_2(lr, ur, vr, (alpha ? ar : NULL), yp, cp), dst, width, __VA_ARGS__); } \
    static void name##_1_c(SWOY_1_ARGS) \
    { worker(SWOY_1(lr, ur, vr, (alpha ? ar : NULL), cp), dst, width, __VA_ARGS__); }

SWOY_THREE(yuv2monowhite, 0, swoy_mono, c, row, 255)
SWOY_THREE(yuv2monoblack, 0, swoy_mono, c, row, 0)
SWOY_THREE(yuv2yuyv422, 0, swoy_pair, 8, SWOY_ORDER(0, 1, 3, 2))
SWOY_THREE(yuv2yvyu422, 0, swoy_pair, 8, SWOY_ORDER(0, 3, 1, 2))
SWOY_THREE(yuv2uyvy422, 0, swoy_pair, 8, SWOY_ORDER(1, 0, 2, 3))
SWOY_FILTER(yuv2y210le, swoy_pair, 10, SWOY_ORDER(0, 2, 6, 4))
SWOY_FILTER(yuv2y212le, swoy_pair, 12, SWOY_ORDER(0, 2, 6, 4))
SWOY_FILTER(yuv2y216le, swoy_pair, 16, SWOY_ORDER(0, 2, 6, 4))

SWOY_THREE(yuv2ya8, 1, swoy_ya, 8, 0)
SWOY_THREE(yuv2ya16le, 1, swoy_ya, 16, 0)
SWOY_THREE(yuv2ya16be, 1, swoy_ya, 16, 1)
SWOY_THREE(yuv2vuyX, 1, swoy_full, 8, 4, SWOY_ORDER(2, 1, 0, 3), 0, 0)
SWOY_THREE(yuv2ayuv, 1, swoy_full, 8, 4, SWOY_ORDER(1, 2, 3, 0), 0, 0)
SWOY_THREE(yuv2uyva, 1, swoy_full, 8, 4, SWOY_ORDER(1, 0, 2, 3), 0, 0)
SWOY_THREE(yuv2vyu444, 0, swoy_full, 8, 3, SWOY_ORDER(1, 2, 0, 0), 0, 0)
SWOY_FILTER(yuv2xv30le, swoy_full, 10, 4, 0, 0, 0)
SWOY_FILTER(yuv2v30xle, swoy_full, 10, 4, 0, 2, 0)
#define SWOY_WIDE(endian, big) \
    SWOY_FILTER(yuv2ayuv64##endian, swoy_full, 16, 8, SWOY_ORDER(2, 4, 6, 0), 0, big) \
    SWOY_FILTER(yuv2xv48##endian, swoy_full, 16, 8, SWOY_ORDER(2, 0, 4, 6), 0, big) \
    SWOY_FILTER(yuv2xv36##endian, swoy_full, 12, 8, SWOY_ORDER(2, 0, 4, 6), 4, big)
SWOY_WIDE(le, 0)
SWOY_WIDE(be, 1)
