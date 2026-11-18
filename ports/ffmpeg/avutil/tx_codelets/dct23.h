/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_dct23.h"

bool VIVE_TX_ROOT(vive_dct23_child)(uint64_t opaque, uint64_t current, uint64_t length,
                                    uint64_t inverse, uint64_t flags, uint64_t scale,
                                    uint64_t *status)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)opaque;
#if defined(TX_DOUBLE)
    SCALE_TYPE gain = av_int2double(scale);
#else
    SCALE_TYPE gain = av_int2float(scale);
#endif
    s->len = (int)current;
    *status = (int64_t)ff_tx_init_subtx(s, TX_TYPE(RDFT), flags, NULL, (int)length,
                                        (int)inverse, &gain);
    return true;
}

bool VIVE_TX_ROOT(vive_dct23_tablemem)(uint64_t opaque, uint64_t bytes, uint64_t count,
                                       uint64_t inverse, uint64_t *status)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)opaque;
    s->exp = av_malloc(bytes);
    if (!s->exp) {
        *status = (int64_t)AVERROR(ENOMEM);
        return true;
    }
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_dct23_table)((uint8_t *)s->exp, bytes, count,
                                                     inverse, HAVE_BIGENDIAN));
    *status = 0;
    return true;
}

static av_cold int TX_NAME(ff_tx_dct_init)(AVTXContext *s, const FFTXCodelet *cd,
                                           uint64_t flags, FFTXCodeletOptions *opts,
                                           int len, int inv, const void *scale)
{
    uint64_t status;
#if defined(TX_DOUBLE)
    uint64_t bits = av_double2int(*(const SCALE_TYPE *)scale);
#else
    uint64_t bits = av_float2int(*(const SCALE_TYPE *)scale);
#endif
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_dct23_init)((uintptr_t)s, len, s->len, inv,
                                                   flags, bits, &status));
    return (int)status;
}

static void vive_tx_dct23(AVTXContext *s, void *dst, void *src, int inverse)
{
    const size_t n = s->len, width = sizeof(TXSample);
    const size_t table_size = (n >> 1) * 3 * width;
    const uint8_t *table = (const uint8_t *)s->exp;
    uint64_t stride;
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_dct23_pre)(src, (n + inverse) * width, table, table_size,
                                                  n, inverse, HAVE_BIGENDIAN, &stride));
    s->fn[0](&s->sub[0], dst, src, stride);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_dct23_post)(dst, (n + !inverse) * width, table, table_size,
                                                   n, inverse, HAVE_BIGENDIAN));
}

static void TX_NAME(ff_tx_dctII)(AVTXContext *s, void *dst, void *src, ptrdiff_t stride)
{
    vive_tx_dct23(s, dst, src, 0);
}

static void TX_NAME(ff_tx_dctIII)(AVTXContext *s, void *dst, void *src, ptrdiff_t stride)
{
    vive_tx_dct23(s, dst, src, 1);
}
