/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config_io.h"
#include "libavutil/intfloat.h"

bool vbi_set_bypass(uint64_t raw, uint64_t flag)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)raw;
    BiquadsContext *s = out->src->priv;
    s->bypass = flag;
    return true;
}

bool vbi_warn_frequency(uint64_t raw)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)raw;
    av_log(out->src, AV_LOG_WARNING, "Invalid frequency and/or width!\n");
    return true;
}

bool vbi_trace_taps(uint64_t raw, uint64_t a0, uint64_t a1, uint64_t a2,
                    uint64_t b0, uint64_t b1, uint64_t b2)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)raw;
    av_log(out->src, AV_LOG_VERBOSE, "a=%f %f %f:b=%f %f %f\n",
           av_int2double(a0), av_int2double(a1), av_int2double(a2),
           av_int2double(b0), av_int2double(b1), av_int2double(b2));
    return true;
}

bool vbi_set_format(uint64_t raw)
{
    AVFilterLink *out = (AVFilterLink *)(uintptr_t)raw;
    pass_set_format(out->src->priv, out->src->inputs[0]->format);
    return true;
}

static int config_filter(AVFilterLink *out, int reset)
{
    AVFilterLink *in = out->src->inputs[0];
    BiquadsContext *s = out->src->priv;
    uint64_t why;
    if (!vive_biquad_configure((const uint8_t *)s->oa, sizeof(s->oa), (const uint8_t *)s->ob, sizeof(s->ob),
                               (uint8_t *)s->a_double, sizeof(s->a_double), (uint8_t *)s->b_double, sizeof(s->b_double),
                               (uint8_t *)s->a_float, sizeof(s->a_float), (uint8_t *)s->b_float, sizeof(s->b_float),
                               (uintptr_t)out, reset, s->filter_type, s->width_type, s->poles, s->csg,
                               s->transform_type, s->normalize, s->order, s->block_samples,
                               av_double2int(in->sample_rate), av_double2int(s->frequency),
                               av_double2int(s->width), av_double2int(s->gain), HAVE_BIGENDIAN,
                               -(int64_t)AVERROR(EINVAL), -(int64_t)AVERROR(ENOMEM), &why))
        return AVERROR_BUG;
    return -(int64_t)why;
}
