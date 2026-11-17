/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_TX_FACTORS_H
#define VIVE_TX_FACTORS_H
#include <stdbool.h>
#include <stdint.h>

extern bool VIVE_TX_ROOT(vive_tx_fft_factor)(const uint8_t *, size_t, const uint8_t *, size_t,
                                             uint8_t *, size_t, uint8_t *, size_t,
                                             uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                                             uint64_t, uint64_t);

/* The SSE cosine row for bins 1/6 multiplies by its signed middle twiddle.
 * AVX retains this layout for doubles. FMA follows the usual expression.
 * Runtime CPU masking leaves these compiler-selected operations unchanged. */
static inline unsigned ff_vive_fft7_signed_product(void)
{
#if defined(__SSE2__) && !defined(__FMA__) && !defined(__FMA4__) && \
    (defined(TX_DOUBLE) || (defined(TX_FLOAT) && !defined(__AVX__)))
    return 1;
#else
    return 0;
#endif
}

/* A partial overlap is a single live mutable buffer. Keep both byte origins:
 * the Q31 nine-point writer reloads its DC input after writing its first bin. */
static inline bool ff_vive_fft_factor(TXComplex *out, TXComplex *in, ptrdiff_t stride,
                                      unsigned length, unsigned permutation, const TXSample *weights)
{
    const int first[] = {0, 0, 1, 2}, last[] = {4, 12, 13, 14};
    ptrdiff_t a = stride * (length == 5 ? first[permutation] : 0);
    ptrdiff_t b = stride * (length == 5 ? last[permutation] : (int)length - 1);
    uintptr_t src = (uintptr_t)in, src_end = src + length * sizeof(*in);
    uintptr_t low = (uintptr_t)(out + FFMIN(a, b)), high = (uintptr_t)(out + FFMAX(a, b) + 1);
    int overlap = src < high && low < src_end;
    if (overlap) {
        low = FFMIN(low, src);
        high = FFMAX(high, src_end);
    }
    TXComplex scratch[15];
    size_t n = length == 7 ? 6 : length == 9 ? 8 : 12;
    return VIVE_TX_ROOT(vive_tx_fft_factor)(overlap ? NULL : (const uint8_t *)in,
           overlap ? 0 : length * sizeof(*in), (const uint8_t *)weights, n * sizeof(*weights),
           (uint8_t *)low, high - low, (uint8_t *)scratch, length == 15 ? sizeof(scratch) : 0,
           length, permutation, overlap ? src - low : 0, (uintptr_t)out - low,
           (uint64_t)stride * sizeof(*out), HAVE_BIGENDIAN, ff_vive_fft7_signed_product());
}
#endif
