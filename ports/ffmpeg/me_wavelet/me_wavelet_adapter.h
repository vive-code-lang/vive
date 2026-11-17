/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_ME_WAVELET_LOCAL
#include VIVE_ME_WAVELET_LOCAL
#else
#include "me_wavelet.h"
#endif

void ff_spatial_dwt(DWTELEM *buffer, DWTELEM *temp, int width, int height, int stride,
                    int type, int decomposition_count)
{
    const ptrdiff_t last = height ? (ptrdiff_t)(height - 1) * stride : 0;
    const ptrdiff_t low = last < 0 ? last : 0;
    const size_t cells = height ? (size_t)(last < 0 ? -last : last) + width : 0;
    vive_snow_forward_dwt((uint8_t *)(low ? buffer + low : buffer), cells * sizeof(*buffer),
                          (uint8_t *)temp, width * sizeof(*temp), -low, width, height,
                          stride, type, decomposition_count, HAVE_BIGENDIAN);
}

static inline int snow_block_score(const uint8_t *a, const uint8_t *b, ptrdiff_t pitch,
                                   int width, int height, int type)
{
    DWTELEM block[32 * 32], row[32];
    const ptrdiff_t last = (height - 1) * pitch;
    const ptrdiff_t low = last < 0 ? last : 0;
    const size_t bytes = (size_t)(last < 0 ? -last : last) + width;
    uint64_t score = 0;
    av_assert1(width == height);
    vive_snow_wavelet_score(a + low, bytes, b + low, bytes, (uint8_t *)block, sizeof(block),
                            (uint8_t *)row, sizeof(row), -low, pitch, width, height, type,
                            HAVE_BIGENDIAN, &score);
    av_assert1((int)score >= 0);
    return (int)score;
}

#define WAVELET_CMP(name, scope, width, type) \
scope int name(MPVEncContext *ctx, const uint8_t *a, const uint8_t *b, ptrdiff_t pitch, int h) \
{ return snow_block_score(a, b, pitch, width, h, type); }
WAVELET_CMP(w53_8_c,      static,  8, DWT_53)
WAVELET_CMP(w97_8_c,      static,  8, DWT_97)
WAVELET_CMP(w53_16_c,     static, 16, DWT_53)
WAVELET_CMP(w97_16_c,     static, 16, DWT_97)
WAVELET_CMP(ff_w53_32_c,        , 32, DWT_53)
WAVELET_CMP(ff_w97_32_c,        , 32, DWT_97)
#undef WAVELET_CMP

av_cold void ff_dsputil_init_dwt(MECmpContext *c)
{
    c->w53[0] = w53_16_c;
    c->w53[1] = w53_8_c;
    c->w97[0] = w97_16_c;
    c->w97[1] = w97_8_c;
}
