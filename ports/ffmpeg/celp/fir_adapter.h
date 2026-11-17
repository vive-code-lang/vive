/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_CELP_FIR_ADAPTER_H
#define VIVE_CELP_FIR_ADAPTER_H
#include "fir_api.h"
#include "overlap_view.h"
#include "libavutil/intfloat.h"

static inline bool vive_celp_circ_addf(float *out, const float *in, const float *lagged,
                                       int lag, float gain, int n, unsigned schedule)
{
    size_t bytes = (size_t)n * sizeof(*out);
    uint8_t *dst = (uint8_t *)out;
    FFViveOverlapView x = ff_vive_overlap_view((const uint8_t *)in, bytes, dst, bytes);
    FFViveOverlapView y = ff_vive_overlap_view((const uint8_t *)lagged, bytes, dst, bytes);
    return vive_celp_circ_add(x.prefix, x.before, x.suffix, x.after, y.prefix, y.before,
                              y.suffix, y.after, dst, bytes, x.middle, x.shared, y.middle,
                              y.shared, lag, av_float2int(gain),
                              (uint64_t)(uintptr_t)out - (uint64_t)(uintptr_t)in,
                              (uint64_t)(uintptr_t)out - (uint64_t)(uintptr_t)lagged,
                              schedule, HAVE_BIGENDIAN);
}

static inline bool vive_celp_zero_synthesis_filterf(float *out, const float *coeff, const float *in,
                                                   int count, int order, unsigned schedule)
{
    if (count <= 0)
        return true;
    size_t samples = count, taps = FFMAX(order, 0);
    size_t bytes = samples * sizeof(*out);
    uint8_t *dst = (uint8_t *)out;
    FFViveOverlapView x = ff_vive_overlap_view((const uint8_t *)(in - taps),
                                               (samples + taps) * sizeof(*in), dst, bytes);
    FFViveOverlapView y = ff_vive_overlap_view((const uint8_t *)coeff, taps * sizeof(*coeff), dst, bytes);
    return vive_celp_fir(x.prefix, x.before, x.suffix, x.after, y.prefix, y.before,
                         y.suffix, y.after, dst, bytes, x.middle, x.shared, y.middle,
                         y.shared, taps, schedule, HAVE_BIGENDIAN);
}
#endif
