/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale_output.h>
#include <swscale_output_rows.h>
#include <vive_swscale_output_x86.h>
#include <swscale_output_x86_bind.h>
#include "libavutil/avassert.h"

/* The final two rows use FFmpeg's exact-width callback table. Other rows
 * lend the checked worker the same complete groups as the selected writer. */
static void swsx_one(const int16_t *src, uint8_t *dst, int width, const uint8_t *dither,
                     int phase, int bits)
{
    size_t bytes = 1 + (bits != 8), n = swso_row_pixels(dst, FFALIGN(width, 16), bytes);
    av_assert0(vive_sws_out_plane_single((const uint8_t *)src, n * (bits == 16 ? 4 : 2),
                                        dither, bits == 8 ? 8 : 0, dst, n * bytes,
                                        n, bits, 0, 0, phase ? 3 : 0, bytes, 0));
}

static void swsx_many(const int16_t *f, int taps, const int16_t **src, uint8_t *dst,
                      int width, const uint8_t *dither, int phase, int bits)
{
    uint32_t accum[64];
    size_t bytes = 1 + (bits != 8), n = swso_row_pixels(dst, FFALIGN(width, 8), bytes);
    av_assert0(vive_sws_out_plane_rows((uintptr_t)src, (const uint8_t *)f, taps * sizeof(*f),
                                      dither, bits == 8 ? 8 : 0, dst, n * bytes,
                                      (uint8_t *)accum, sizeof(accum), n, bits, 0, 0,
                                      phase ? 3 : 0, bytes, 0));
}

#define SWSX_PLANES(B) \
static void swsx_one_##B(const int16_t *s, uint8_t *d, int n, const uint8_t *t, int p) \
{ swsx_one(s, d, n, t, p, B); } \
static void swsx_many_##B(const int16_t *f, int taps, const int16_t **s, uint8_t *d, \
                          int n, const uint8_t *t, int p) \
{ swsx_many(f, taps, s, d, n, t, p, B); }
SWSX_PLANES(8)
SWSX_PLANES(9)
SWSX_PLANES(10)
SWSX_PLANES(16)
#undef SWSX_PLANES

static void swsx_centered(const int16_t *s, uint8_t *d, int width, const uint8_t *t, int p)
{
    size_t n = swso_row_pixels(d, FFALIGN(width, 16), 2);
    av_assert0(vive_sws_x86_centered_single((const uint8_t *)s, n * 4, d, n * 2, n));
}

/* Aligned SSE3/AVX2 bodies use eight dither lanes. Their MMX tail (or an
 * entire unaligned row) broadcasts four. Every tail writes eight samples. */
#define SWSX_FAST(STEP) \
static void swsx_fast_##STEP(const int16_t *f, int taps, const int16_t **src, uint8_t *dst, \
                             int width, const uint8_t *dither, int phase) \
{ \
    size_t n = swso_row_pixels(dst, FFALIGN(width, 8), 1); \
    size_t wide = STEP == 8 || ((uintptr_t)dst & 15) ? 0 : width / STEP * STEP; \
    av_assert0(vive_sws_x86_fast_plane((uintptr_t)src, (const uint8_t *)f, taps * sizeof(*f), \
                                       dither, 8, dst, n, n, wide, phase ? 3 : 0)); \
}
SWSX_FAST(8)
SWSX_FAST(32)
SWSX_FAST(64)
#undef SWSX_FAST

static void swsx_nv(enum AVPixelFormat format, const uint8_t *dither, const int16_t *f,
                    int taps, const int16_t **u, const int16_t **v, uint8_t *dst, int width)
{
    size_t n = swso_row_pixels(dst, FFALIGN(width, 8), 2);
    unsigned reversed = format == AV_PIX_FMT_NV21 || format == AV_PIX_FMT_NV42;
    av_assert0(vive_sws_x86_interleaved((uintptr_t)u, (uintptr_t)v, (const uint8_t *)f,
                                       taps * sizeof(*f), dither, 8, dst, n * 2, n, reversed));
}

#if HAVE_MMXEXT_INLINE
static void swsx_yuyv(const int16_t **l, const int16_t **u, const int16_t **v,
                      const int16_t *lw, int ln, const int16_t *cw, int cn,
                      uint8_t *dst, int width, int mode, int yp, int cp)
{
    size_t n = 2 * swso_row_pixels(dst, FFALIGN(width, 8) / 2, 4);
    av_assert0(vive_sws_x86_yuyv((uintptr_t)l, (uintptr_t)u, (uintptr_t)v,
                                (const uint8_t *)lw, ln * sizeof(*lw),
                                (const uint8_t *)cw, cn * sizeof(*cw), dst, n * 2,
                                n, mode, yp, cp));
}

static void swsx_yuyv1(SwsInternal *c, const int16_t *l, const int16_t *u[2],
                       const int16_t *v[2], const int16_t *a, uint8_t *dst,
                       int width, int cp, int y)
{
    swsx_yuyv(&l, u, v, NULL, 0, NULL, 0, dst, width, 1, 0, cp);
}

static void swsx_yuyv2(SwsInternal *c, const int16_t *l[2], const int16_t *u[2],
                       const int16_t *v[2], const int16_t *a[2], uint8_t *dst,
                       int width, int yp, int cp, int y)
{
    swsx_yuyv(l, u, v, NULL, 0, NULL, 0, dst, width, 2, yp, cp);
}

static void swsx_yuyvX(SwsInternal *c, const int16_t *lw, const int16_t **l, int ln,
                       const int16_t *cw, const int16_t **u, const int16_t **v, int cn,
                       const int16_t **a, uint8_t *dst, int width, int y)
{
    swsx_yuyv(l, u, v, lw, ln, cw, cn, dst, width,
              c->opts.flags & SWS_ACCURATE_RND ? 3 : 0, 0, 0);
}
#endif

/* Match the pointer actually installed by this FFmpeg build. A binary
 * with a restricted CPU mask or without external assembly keeps its own
 * selection, including the planar fallbacks on the last two output rows. */
void ff_vive_sws_output_x86_bind(SwsInternal *c, yuv2planar1_fn one, yuv2planarX_fn many,
                                 yuv2interleavedX_fn nv, yuv2packed1_fn p1, yuv2packed2_fn p2,
                                 yuv2packedX_fn px)
{
#define SWSX_ONE(B, CPU) if (one == ff_yuv2plane1_##B##_##CPU) c->yuv2plane1 = swsx_one_##B
#define SWSX_MANY(B, CPU) if (many == ff_yuv2planeX_##B##_##CPU) c->yuv2planeX = swsx_many_##B
#define SWSX_8_10(FN, CPU) FN(8, CPU); FN(9, CPU); FN(10, CPU)
#if HAVE_MMXEXT_EXTERNAL
    if (many == yuv2yuvX_mmxext) c->yuv2planeX = swsx_fast_8;
#if ARCH_X86_32 && !HAVE_ALIGNED_STACK
    SWSX_MANY(8, mmxext);
#endif
#endif
#if HAVE_SSE2_EXTERNAL
    SWSX_8_10(SWSX_ONE, sse2);
    SWSX_8_10(SWSX_MANY, sse2);
    if (one == ff_yuv2plane1_16_sse2) c->yuv2plane1 = swsx_centered;
#endif
#if HAVE_SSE3_EXTERNAL
    if (many == yuv2yuvX_sse3) c->yuv2planeX = swsx_fast_32;
#endif
#if HAVE_SSE4_EXTERNAL
    SWSX_8_10(SWSX_MANY, sse4);
    SWSX_MANY(16, sse4);
    SWSX_ONE(16, sse4);
#endif
#if HAVE_AVX_EXTERNAL
    SWSX_8_10(SWSX_ONE, avx);
    SWSX_8_10(SWSX_MANY, avx);
    SWSX_ONE(16, avx);
#endif
#if HAVE_AVX2_EXTERNAL
    if (many == yuv2yuvX_avx2) c->yuv2planeX = swsx_fast_64;
#if ARCH_X86_64
    if (nv == ff_yuv2nv12cX_avx2 || nv == ff_yuv2nv21cX_avx2) c->yuv2nv12cX = swsx_nv;
#endif
#endif
#if HAVE_MMXEXT_INLINE
    if (p1 == yuv2yuyv422_1_mmxext) c->yuv2packed1 = swsx_yuyv1;
    if (p2 == yuv2yuyv422_2_mmxext) c->yuv2packed2 = swsx_yuyv2;
    if (px == yuv2yuyv422_X_mmxext || px == yuv2yuyv422_X_ar_mmxext)
        c->yuv2packedX = swsx_yuyvX;
#endif
#undef SWSX_ONE
#undef SWSX_MANY
#undef SWSX_8_10
}
