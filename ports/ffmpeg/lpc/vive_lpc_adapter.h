/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_LPC_ADAPTER_H
#define VIVE_AVCODEC_LPC_ADAPTER_H
#include <math.h>
#include <string.h>
#include "libavutil/error.h"
#include "lpc_arithmetic.h"
#include "vive_lpc.h"

/* LPCContext callbacks have no context argument. Select the function once
 * in ff_lpc_init, retaining the CPU mask even if the caller changes it. */
static void vive_lpc_window_part(const int32_t *in, ptrdiff_t len, double *out,
                                  unsigned profile)
{
    unsigned mode = vive_lpc_scalar_mode() | profile;
#if ARCH_RISCV && HAVE_RVV && __riscv_xlen >= 64
    if (profile == 3)
        mode |= ff_get_rv_vlenb() << 8;
#endif
    vive_ff_lpc_callback_window((const uint8_t *)in, len * sizeof(*in),
                                (uint8_t *)out, len * sizeof(*out),
                                len, HAVE_BIGENDIAN, mode);
}

static void vive_lpc_corr_part(const double *in, ptrdiff_t len, int lag,
                               double *out, unsigned profile)
{
    int paired = profile == 4;
    size_t lead = paired ? lag : profile == 16 ? 0 : 1;
    size_t skip = paired && ((uintptr_t)in & 15);
    size_t size = lead + skip + len + (paired && (len & 1));
    vive_ff_lpc_callback_correlate((const uint8_t *)(in - lead), size * sizeof(*in),
                                   (uint8_t *)out, (lag + 1) * sizeof(*out),
                                   lead + skip, len, lag, HAVE_BIGENDIAN,
                                   vive_lpc_scalar_mode() | profile);
}

#define VIVE_LPC_WINDOW(name, profile)                                      \
    static void name(const int32_t *in, ptrdiff_t n, double *out)            \
    { vive_lpc_window_part(in, n, out, profile); }
VIVE_LPC_WINDOW(vive_lpc_window_scalar, 0)
VIVE_LPC_WINDOW(vive_lpc_window_pair, 1)
VIVE_LPC_WINDOW(vive_lpc_window_four, 2)
VIVE_LPC_WINDOW(vive_lpc_window_variable, 3)
#undef VIVE_LPC_WINDOW

#define VIVE_LPC_CORRELATE(name, profile)                                   \
    static void name(const double *in, ptrdiff_t n, int lag, double *out)    \
    { vive_lpc_corr_part(in, n, lag, out, profile); }
VIVE_LPC_CORRELATE(vive_lpc_corr_scalar, 0)
VIVE_LPC_CORRELATE(vive_lpc_corr_pair, 4)
VIVE_LPC_CORRELATE(vive_lpc_corr_variable, 16)
#undef VIVE_LPC_CORRELATE

static inline void vive_lpc_init_dsp(LPCContext *s)
{
    static void (*const windows[])(const int32_t *, ptrdiff_t, double *) = {
        vive_lpc_window_scalar, vive_lpc_window_pair,
        vive_lpc_window_four, vive_lpc_window_variable,
    };
    s->vive_arithmetic = vive_lpc_arithmetic(s->max_order);
    s->lpc_apply_welch_window = windows[s->vive_arithmetic & 3];
    s->lpc_compute_autocorr = s->vive_arithmetic & 16 ? vive_lpc_corr_variable :
                              s->vive_arithmetic & 4 ? vive_lpc_corr_pair : vive_lpc_corr_scalar;
}

static int vive_lpc_ref_i32(LPCContext *s, const int32_t *samples, int order, double *refs)
{
    int count = s->blocksize;
    bool ok = vive_ff_lpc_ref_i32((const uint8_t *)samples, count * sizeof(*samples),
                 (uint8_t *)refs, order * sizeof(*refs), (uint8_t *)s->windowed_samples,
                 count * sizeof(double), (uint8_t *)s->lls_models, sizeof(s->lls_models),
                 count, order, HAVE_BIGENDIAN, s->vive_arithmetic);
    return ok ? order : AVERROR_INVALIDDATA;
}

static double vive_lpc_ref_f32(LPCContext *s, const float *samples, int count, int order,
                               double *refs)
{
    size_t origin = s->windowed_samples - s->windowed_buffer;
    uint64_t bits;
    double ratio;
    if (!vive_ff_lpc_ref_f32((const uint8_t *)samples, count * sizeof(*samples),
            (uint8_t *)refs, order * sizeof(*refs), (uint8_t *)s->windowed_buffer,
            (origin + s->blocksize + 2) * sizeof(double), (uint8_t *)s->lls_models, sizeof(s->lls_models),
            count, order, origin, HAVE_BIGENDIAN, s->vive_arithmetic, &bits))
        return NAN;
    memcpy(&ratio, &bits, sizeof(ratio));
    return ratio;
}

static int vive_lpc_coefficients(LPCContext *s, const int32_t *samples,
                                 int count, int lo, int hi, int precision,
                                 int32_t coefs[][MAX_LPC_ORDER], int *shifts,
                                 enum FFLPCType kind, int passes, int method,
                                 int min_shift, int max_shift, int zero_shift)
{
    av_assert2(hi >= MIN_LPC_ORDER && hi <= MAX_LPC_ORDER && kind > FF_LPC_TYPE_FIXED);
    av_assert0(kind == FF_LPC_TYPE_CHOLESKY || kind == FF_LPC_TYPE_LEVINSON);
    if (s->blocksize != count || s->max_order != hi || s->lpc_type != kind) {
        ff_lpc_end(s);
        int ret = ff_lpc_init(s, count, hi, kind);
        if (ret < 0)
            return ret;
    }
    /* The two existing LLS models already own the coefficient/covariance
     * storage. The window retains its zero-padded prefix for the other
     * analysis entry points sharing this context. */
    uint64_t order;
    if (!vive_ff_lpc_fit((const uint8_t *)samples, count * sizeof(*samples),
                         (uint8_t *)coefs, hi * sizeof(*coefs),
                         (uint8_t *)shifts, hi * sizeof(*shifts),
                         (uint8_t *)s->lls_models, sizeof(s->lls_models),
                         (uint8_t *)s->windowed_samples, count * sizeof(double),
                         count, lo, hi, precision, kind, passes > 0 ? passes : 0,
                         method, min_shift, max_shift, zero_shift, HAVE_BIGENDIAN,
                         s->vive_arithmetic, &order))
        return AVERROR_INVALIDDATA;
    return (int)order;
}
#endif
