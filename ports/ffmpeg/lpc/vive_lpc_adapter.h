/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_AVCODEC_LPC_ADAPTER_H
#define VIVE_AVCODEC_LPC_ADAPTER_H
#include "libavutil/error.h"
#include "lpc_arithmetic.h"
#include "vive_lpc.h"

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
    uint64_t bits;
    double ratio;
    if (!vive_ff_lpc_ref_f32((const uint8_t *)samples, count * sizeof(*samples),
            (uint8_t *)refs, order * sizeof(*refs), (uint8_t *)s->windowed_samples,
            count * sizeof(double), (uint8_t *)s->lls_models, sizeof(s->lls_models),
            count, order, HAVE_BIGENDIAN, s->vive_arithmetic, &bits))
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
