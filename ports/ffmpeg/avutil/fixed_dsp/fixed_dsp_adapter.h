/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifdef VIVE_FIXED_DSP_LOCAL
#include VIVE_FIXED_DSP_LOCAL
#else
#include "vive_fixed_dsp.h"
#endif
#include "overlap_view.h"

#define FIXED_VIEW(v) (v).prefix, (v).before, (v).suffix, (v).after, (v).middle, (v).shared

static inline FFViveOverlapView fixed_input(const int32_t *src, size_t n,
                                            uint8_t *dst, size_t bytes)
{
    return ff_vive_overlap_view((const uint8_t *)src, n * sizeof(*src), dst, bytes);
}

static void fixed_product(int *dst, const int *a, const int *b, const int *c, int len, unsigned kind)
{
    size_t n = FFMAX(len, 0), bytes = n * sizeof(*dst);
    uint8_t *out = (uint8_t *)dst;
    FFViveOverlapView x = fixed_input(a, n, out, bytes);
    FFViveOverlapView y = fixed_input(b, n, out, bytes);
    FFViveOverlapView z = fixed_input(c, c ? n : 0, out, bytes);
    vive_av_fixed_product(out, bytes, FIXED_VIEW(x), FIXED_VIEW(y), FIXED_VIEW(z),
                          kind, HAVE_BIGENDIAN);
}

static void vector_fmul_c(int *d, const int *a, const int *b, int n)
{
    fixed_product(d, a, b, NULL, n, 0);
}

static void vector_fmul_add_c(int *d, const int *a, const int *b, const int *c, int n)
{
    fixed_product(d, a, b, c, n, 1);
}

static void vector_fmul_reverse_c(int *d, const int *a, const int *b, int n)
{
    fixed_product(d, a, b, NULL, n, 2);
}

static void fixed_window(uint8_t *out, const int32_t *s0, const int32_t *s1,
                         const int32_t *win, int len, unsigned scaled, unsigned bits)
{
    size_t n = FFMAX(len, 0), bytes = 2 * n * (scaled ? sizeof(int16_t) : sizeof(int32_t));
    FFViveOverlapView a = fixed_input(s0, n, out, bytes);
    FFViveOverlapView b = fixed_input(s1, n, out, bytes);
    FFViveOverlapView w = fixed_input(win, 2 * n, out, bytes);
    vive_av_fixed_window(out, bytes, FIXED_VIEW(a), FIXED_VIEW(b), FIXED_VIEW(w),
                         n, scaled, bits, HAVE_BIGENDIAN);
}

static void vector_fmul_window_scaled_c(int16_t *d, const int32_t *a, const int32_t *b,
                                       const int32_t *w, int n, uint8_t bits)
{
    fixed_window((uint8_t *)d, a, b, w, n, 1, bits);
}

static void vector_fmul_window_c(int32_t *d, const int32_t *a, const int32_t *b,
                                const int32_t *w, int n)
{
    fixed_window((uint8_t *)d, a, b, w, n, 0, 0);
}

static int scalarproduct_fixed_c(const int *a, const int *b, int len)
{
    size_t bytes = (size_t)FFMAX(len, 0) * sizeof(*a);
    uint64_t value;
    vive_av_fixed_dot((const uint8_t *)a, bytes, (const uint8_t *)b, bytes, HAVE_BIGENDIAN, &value);
    return (int32_t)value;
}

static void butterflies_fixed_c(int *restrict a, int *restrict b, int len)
{
    size_t bytes = (size_t)FFMAX(len, 0) * sizeof(*a);
    vive_av_fixed_butterflies((uint8_t *)a, bytes, (uint8_t *)b, bytes, HAVE_BIGENDIAN);
}
#undef FIXED_VIEW
