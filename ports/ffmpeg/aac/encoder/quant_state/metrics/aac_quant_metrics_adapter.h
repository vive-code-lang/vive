/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg aacenc_utils.h, Copyright (C) 2015 Rostislav Pehlivanov. */
#ifndef VIVE_AAC_QUANT_METRICS_ADAPTER_H
#define VIVE_AAC_QUANT_METRICS_ADAPTER_H
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_aac_quant_metrics.h"

static inline float pos_pow34(float a)
{
    uint64_t value;
    av_assert0(vive_aac_qmetric_pow34(av_float2int(a), &value));
    return av_int2float(value);
}

static inline int quant(float coef, float Q, float rounding)
{
    uint64_t index;
    av_assert0(vive_aac_qmetric_quant(av_float2int(coef), av_float2int(Q),
                                      av_float2int(rounding), &index));
    return (int)index;
}

static inline size_t vive_aac_group_span(int group, int width)
{
    return group > 0 && width > 0 ? ((size_t)(group - 1) * 128 + width) * sizeof(float) : 0;
}

static inline float find_max_val(int group, int width, const float *scaled)
{
    uint64_t value;
    size_t bytes = vive_aac_group_span(group, width);
    av_assert0(vive_aac_qmetric_peak((const uint8_t *)scaled, bytes, bytes ? group : 0,
                                     bytes ? width : 0, HAVE_BIGENDIAN, &value));
    return av_int2float(value);
}

static inline int find_min_book(float peak, int sf)
{
    uint64_t book;
    av_assert0(vive_aac_qmetric_book(av_float2int(peak), sf,
                                     (const uint8_t *)ff_aac_pow34sf_tab, sizeof(ff_aac_pow34sf_tab),
                                     aac_maxval_cb, sizeof(aac_maxval_cb), HAVE_BIGENDIAN, &book));
    return (int)book;
}

static inline float find_form_factor(int group, int width, float threshold,
                                     const float *scaled, float slope)
{
    uint64_t value;
    size_t bytes = vive_aac_group_span(group, width);
    av_assert0(vive_aac_qmetric_form((const uint8_t *)scaled, bytes, bytes ? group : 0,
                                     bytes ? width : 0, av_float2int(threshold),
                                     av_float2int(slope), HAVE_BIGENDIAN, &value));
    return av_int2float(value);
}

static inline uint8_t coef2minsf(float coef)
{
    uint64_t scale;
    av_assert0(vive_aac_qmetric_minsf(av_float2int(coef), &scale));
    return (uint8_t)scale;
}

static inline uint8_t coef2maxsf(float coef)
{
    uint64_t scale;
    av_assert0(vive_aac_qmetric_maxsf(av_float2int(coef), &scale));
    return (uint8_t)scale;
}

static inline int quant_array_idx(float val, const float *array, int count)
{
    uint64_t index;
    size_t bytes = count > 0 ? (size_t)count * sizeof(*array) : 0;
    av_assert0(vive_aac_qmetric_nearest(av_float2int(val), (const uint8_t *)array, bytes,
                                        HAVE_BIGENDIAN, &index));
    return (int)index;
}

static av_always_inline float bval2bmax(float b)
{
    uint64_t bits;
    av_assert0(vive_aac_qmetric_bmax(av_float2int(b), &bits));
    return av_int2float(bits);
}
#endif
