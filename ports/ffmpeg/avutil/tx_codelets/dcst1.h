/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_dcst1.h"

bool VIVE_TX_ROOT(vive_dcst1_sub)(uint64_t opaque, uint64_t current, uint64_t child,
                                  uint64_t flags, uint64_t scale, uint64_t *status)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)opaque;
#if defined(TX_DOUBLE)
    SCALE_TYPE gain = av_int2double(scale);
#else
    SCALE_TYPE gain = av_int2float(scale);
#endif
    s->len = (int)current;
    *status = (int64_t)ff_tx_init_subtx(s, TX_TYPE(RDFT), flags, NULL, (int)child, 0, &gain);
    return true;
}

bool VIVE_TX_ROOT(vive_dcst1_tmp)(uint64_t opaque, uint64_t bytes, uint64_t *status)
{
    AVTXContext *s = (AVTXContext *)(uintptr_t)opaque;
    s->tmp = av_mallocz(bytes);
    *status = s->tmp ? 0 : (int64_t)AVERROR(ENOMEM);
    return true;
}

static av_cold int TX_NAME(ff_tx_dcstI_init)(AVTXContext *s, const FFTXCodelet *cd,
                                             uint64_t flags, FFTXCodeletOptions *opts,
                                             int len, int inv, const void *scale)
{
    uint64_t status;
#if defined(TX_DOUBLE)
    uint64_t gain = av_double2int(*(const SCALE_TYPE *)scale);
#else
    uint64_t gain = av_float2int(*(const SCALE_TYPE *)scale);
#endif
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_dcst1_init)((uintptr_t)s, len, s->len, inv,
               cd->type == TX_TYPE(DST_I), flags, gain, &status));
    return (int)status;
}

static void vive_tx_dcst1(AVTXContext *s, void *dst, void *src, ptrdiff_t stride, int sine)
{
    const size_t width = sizeof(TXSample);
    /* FFmpeg converts its byte stride to a sample stride before indexing. */
    const ptrdiff_t step = (ptrdiff_t)((size_t)stride & -width);
    const ptrdiff_t last = (ptrdiff_t)(s->len - 1) * step;
    const ptrdiff_t lo = FFMIN(0, last), hi = FFMAX(0, last);
    uint64_t child_stride;
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_dcst1)((const uint8_t *)src + lo, hi - lo + width,
               (uint8_t *)s->tmp, ((size_t)s->len + 1) * 2 * width, s->len, (size_t)-lo, step, sine,
               HAVE_BIGENDIAN, &child_stride));
    s->fn[0](&s->sub[0], dst, s->tmp, child_stride);
}

static void TX_NAME(ff_tx_dctI)(AVTXContext *s, void *dst, void *src, ptrdiff_t stride)
{
    vive_tx_dcst1(s, dst, src, stride, 0);
}

static void TX_NAME(ff_tx_dstI)(AVTXContext *s, void *dst, void *src, ptrdiff_t stride)
{
    vive_tx_dcst1(s, dst, src, stride, 1);
}
