/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_SOBEL_ADAPTER_H
#define VIVE_SOBEL_ADAPTER_H
#include "libavutil/intfloat.h"
#include "vive_sobel.h"

static bool sobel_checked(uint8_t *dst, int width, float scale, float bias,
                          const uint8_t *c[], int peak, int step, int fused)
{
    /* setup_3x3 uses one horizontal mirror for all three rows. */
    const uint8_t *base = FFMIN3(c[0], c[1], c[2]);
    size_t left = c[0] - base, center = c[1] - base, right = c[2] - base;
    size_t bytes = (size_t)width * step;
    size_t span = bytes + FFMAX3(left, center, right);
    uint32_t scale_bits = av_float2int(scale), bias_bits = av_float2int(bias);
    if (step == 2) {
        ViveSobelHalfRow *row = HAVE_BIGENDIAN ? vive_sobel_half_be : vive_sobel_half_le;
        return row(base, span, c[4] - center, span, c[7] - center, span, dst, bytes,
                   left, center, right, scale_bits, bias_bits, peak);
    }
#if defined(VIVE_SOBEL_FMA_ROW)
    ViveSobelByteRow *row = fused ? vive_sobel_icl_fma : vive_sobel_byte;
#else
    ViveSobelByteRow *row = fused ? vive_sobel_icl : vive_sobel_byte;
#endif
    return row(base, span, c[4] - center, span, c[7] - center, span, dst, bytes,
               left, center, right, scale_bits, bias_bits);
}

#define SOBEL_CALLBACK(name, step, fused, native) \
static void name(uint8_t *dst, int width, float scale, float bias, const int *matrix, \
                 const uint8_t *c[], int peak, int radius, int dstride, int stride, int size) \
{ \
    if (width && sobel_checked(dst, width, scale, bias, c, peak, step, fused)) \
        return; \
    native(dst, width, scale, bias, matrix, c, peak, radius, dstride, stride, size); \
}

SOBEL_CALLBACK(sobel_checked8, 1, 0, filter_sobel)
SOBEL_CALLBACK(sobel_checked16, 2, 0, filter16_sobel)
#if ARCH_X86_64 && HAVE_AVX512ICL_EXTERNAL
void ff_filter_sobel_avx512icl(uint8_t *, int, float, float, const int *,
                               const uint8_t *[], int, int, int, int, int);
SOBEL_CALLBACK(sobel_checked_icl, 1, 1, ff_filter_sobel_avx512icl)
#endif
#undef SOBEL_CALLBACK

static void select_checked_sobel(ConvolutionContext *s, int planes)
{
    for (int i = 0; i < planes; i++) {
        if (s->filter[i] == filter_sobel)
            s->filter[i] = sobel_checked8;
        else if (s->filter[i] == filter16_sobel)
            s->filter[i] = sobel_checked16;
#if ARCH_X86_64 && HAVE_AVX512ICL_EXTERNAL
        else if (s->filter[i] == ff_filter_sobel_avx512icl)
            s->filter[i] = sobel_checked_icl;
#endif
    }
}
#endif
