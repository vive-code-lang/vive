/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_CELP_FIXED_ADAPTER_H
#define VIVE_FFMPEG_CELP_FIXED_ADAPTER_H
#include "fixed_api.h"
#include "overlap_view.h"
#include "libavutil/avassert.h"

#define CELP_I16_VIEW(v) (v).prefix, (v).before, (v).suffix, (v).after, (v).middle, (v).shared

void ff_celp_convolve_circ(int16_t *out, const int16_t *in,
                           const int16_t *filter, int len)
{
    uint8_t *dst = (uint8_t *)out;
    size_t size = (size_t)len * sizeof(*out);
    FFViveOverlapView input = ff_vive_overlap_view((const uint8_t *)in, size, dst, size);
    FFViveOverlapView coeff = ff_vive_overlap_view((const uint8_t *)filter, size, dst, size);
    av_assert0(vive_celp_convolve(dst, size, CELP_I16_VIEW(input), CELP_I16_VIEW(coeff), HAVE_BIGENDIAN));
}

int ff_celp_lp_synthesis_filter(int16_t *out, const int16_t *filter, const int16_t *in,
                                int len, int order, int stop_on_overflow, int shift, int rounder)
{
    size_t count = FFMAX(len, 0), history = count ? FFMAX(order, 0) : 0;
    uint8_t *dst = (uint8_t *)(history ? out - history : out);
    size_t size = (history + count) * sizeof(*out);
    FFViveOverlapView input = ff_vive_overlap_view((const uint8_t *)in, count * sizeof(*in), dst, size);
    FFViveOverlapView coeff = ff_vive_overlap_view((const uint8_t *)filter, history * sizeof(*filter), dst, size);
    uint64_t refused;
    av_assert0(vive_celp_lp_synthesis(dst, size, CELP_I16_VIEW(input), CELP_I16_VIEW(coeff),
                                      history, stop_on_overflow, shift, (uint32_t)rounder,
                                      HAVE_BIGENDIAN, &refused));
    return refused;
}

#undef CELP_I16_VIEW
#endif
