/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <crusher.h>
#include "libavutil/intfloat.h"

#define VA_CR_MATH(name, operation)                                 \
    bool va_cr_##name(uint64_t raw, uint64_t *result)               \
    {                                                               \
        double x = av_int2double(raw);                              \
        *result = av_double2int(operation);                         \
        return true;                                                \
    }
VA_CR_MATH(sin, sin(x))
VA_CR_MATH(log, log(x))
VA_CR_MATH(exp, exp(x))
VA_CR_MATH(exp2, exp2(x))
VA_CR_MATH(round, round(x))
VA_CR_MATH(mod_one, fmod(x, 1.))
#undef VA_CR_MATH

bool va_cr_round_float(uint64_t raw, uint64_t *result)
{
    *result = av_float2int(roundf(av_int2float((uint32_t)raw)));
    return true;
}

static int config_input(AVFilterLink *inlink)
{
    ACrusherContext *s = inlink->dst->priv;
    const double options[] = { s->level_in, s->level_out, s->bits, s->mix,
                               s->dc, s->aa, s->samples, s->lforange, s->lforate };
    memcpy(s->vive_state, options, sizeof(options));
    if (!vive_crusher_config((uint8_t *)s->vive_state, sizeof(s->vive_state),
                             inlink->sample_rate, HAVE_BIGENDIAN))
        return AVERROR_BUG;
    if (!s->sr)
        s->sr = av_calloc(inlink->ch_layout.nb_channels, sizeof(*s->sr));
    return s->sr ? 0 : AVERROR(ENOMEM);
}

static bool va_crusher_audio(AVFilterContext *ctx, const AVFrame *in, AVFrame *out)
{
    ACrusherContext *s = ctx->priv;
    size_t channels = in->ch_layout.nb_channels;
    size_t bytes = channels * in->nb_samples * sizeof(double);
    bool success = vive_crusher_audio(in == out ? NULL : in->data[0], in == out ? 0 : bytes,
                                      out->data[0], bytes,
                                      (uint8_t *)s->vive_state, sizeof(s->vive_state),
                                      (uint8_t *)s->sr, channels * sizeof(*s->sr), channels,
                                      s->mode, s->is_lfo, ctx->is_disabled, HAVE_BIGENDIAN);
    s->samples = s->vive_state[6];
    return success;
}
