/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "source_link.h"

static av_cold int init(AVFilterContext *ctx)
{
    SineContext *s = ctx->priv;
    size_t bytes = sizeof(*s->sin) << LOG_PERIOD;
    s->sin = av_malloc(bytes);
    if (!s->sin)
        return AVERROR(ENOMEM);
    if (!vive_source_sine_phase(s->phase, sizeof(s->phase), av_double2int(s->frequency),
                                av_double2int(s->beep_factor), s->sample_rate) ||
        !vive_source_sine_table((uint8_t *)s->sin, bytes))
        return AVERROR_BUG;
    return av_expr_parse(&s->samples_per_frame_expr, s->samples_per_frame, var_names,
                         NULL, NULL, NULL, NULL, 0, s);
}

static av_cold int config_props(AVFilterLink *out)
{
    SineContext *s = out->src->priv;
    return ff_vive_source_clock(&s->duration, s->sample_rate, VSS_SINE);
}

static bool vss_sine(AVFilterContext *ctx, AVFrame *frame)
{
    SineContext *s = ctx->priv;
    return vive_source_sine_row((const uint8_t *)s->sin, sizeof(*s->sin) << LOG_PERIOD,
                                s->phase, sizeof(s->phase), frame->data[0],
                                (size_t)frame->nb_samples * sizeof(int16_t), HAVE_BIGENDIAN);
}

static int activate(AVFilterContext *ctx)
{
    SineContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    const double tb = av_q2d(out->time_base);
    double values[VAR_VARS_NB] = { [VAR_N] = ff_filter_link(out)->frame_count_in,
        [VAR_PTS] = s->pts, [VAR_T] = s->pts * tb, [VAR_TB] = tb };
    int requested = lrint(av_expr_eval(s->samples_per_frame_expr, values, s));
    return vss_activate(ctx, &s->pts, s->duration, requested, VSS_SINE, vss_sine);
}
