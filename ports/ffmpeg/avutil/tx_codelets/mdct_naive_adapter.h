/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mdct_scale.h"

bool VIVE_TX_ROOT(vive_tx_fft_mdct_naive_fwd)(const uint8_t *, size_t, uint8_t *, size_t,
                                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool VIVE_TX_ROOT(vive_tx_fft_mdct_naive_inv)(const uint8_t *, size_t, uint8_t *, size_t,
                                               uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
bool VIVE_TX_ROOT(vive_tx_fft_mdct_exp)(const uint8_t *, size_t, uint8_t *, size_t,
                                        uint64_t, uint64_t, uint64_t);

static av_cold int TX_NAME(ff_tx_mdct_naive_init)(AVTXContext *s, const FFTXCodelet *cd,
                                                 uint64_t flags, FFTXCodeletOptions *opts,
                                                 int len, int inv, const void *scale)
{
    vive_tx_mdct_scale(s, scale);
    return 0;
}

/* Preserve the public MDCT's signed byte spacing for unaligned sample slots. */
static void TX_NAME(ff_tx_mdct_naive_fwd)(AVTXContext *s, void *dst,
                                          void *src, ptrdiff_t stride)
{
    const ptrdiff_t width = sizeof(TXSample);
    const ptrdiff_t last = (s->len - 1) * stride;
    const ptrdiff_t lo = FFMIN(0, last), hi = FFMAX(0, last);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_naive_fwd)(src, (size_t)s->len * 2 * width,
               (uint8_t *)dst + lo, hi - lo + width, s->len, -lo, stride,
               av_double2int(s->scale_d), HAVE_BIGENDIAN));
}

static void TX_NAME(ff_tx_mdct_naive_inv)(AVTXContext *s, void *dst,
                                          void *src, ptrdiff_t stride)
{
    const ptrdiff_t width = sizeof(TXSample);
    const ptrdiff_t last = (s->len - 1) * stride;
    const ptrdiff_t lo = FFMIN(0, last), hi = FFMAX(0, last);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_naive_inv)((const uint8_t *)src + lo,
               hi - lo + width, dst, (size_t)s->len * width, s->len, -lo, stride,
               av_double2int(s->scale_d), HAVE_BIGENDIAN));
}

int TX_TAB(ff_tx_mdct_gen_exp)(AVTXContext *s, int *pre_tab)
{
    size_t half = s->len >> 1;
    size_t count = pre_tab ? 2 * half : half;
    s->exp = av_malloc_array(count, sizeof(*s->exp));
    if (!s->exp)
        return AVERROR(ENOMEM);
    av_assert0(VIVE_TX_ROOT(vive_tx_fft_mdct_exp)((const uint8_t *)pre_tab,
               pre_tab ? half * sizeof(*pre_tab) : 0, (uint8_t *)s->exp,
               count * sizeof(*s->exp), s->len, av_double2int(s->scale_d), HAVE_BIGENDIAN));
    return 0;
}
