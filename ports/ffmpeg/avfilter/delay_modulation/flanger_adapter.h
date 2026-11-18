/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <delay_modulation.h>
#include "libavutil/intfloat.h"

static int init(AVFilterContext *ctx)
{
    FlangerContext *s = ctx->priv;
    uint64_t feedback, wet, phase, minimum, depth, dry;
    if (!vive_flanger_gains(av_double2int(s->feedback_gain), av_double2int(s->delay_gain),
                            av_double2int(s->channel_phase), av_double2int(s->delay_min),
                            av_double2int(s->delay_depth), &feedback, &wet, &phase, &minimum, &depth, &dry))
        return AVERROR_BUG;
    s->feedback_gain = av_int2double(feedback);
    s->delay_gain = av_int2double(wet);
    s->channel_phase = av_int2double(phase);
    s->delay_min = av_int2double(minimum);
    s->delay_depth = av_int2double(depth);
    s->in_gain = av_int2double(dry);
    return 0;
}

bool vde_flanger_allocate(uint64_t input, uint64_t frames, uint64_t waves, uint64_t channels)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)input;
    FlangerContext *s = link->dst->priv;
    s->max_samples = frames;
    s->lfo_length = waves;
    s->delay_last = av_calloc(channels, sizeof(*s->delay_last));
    s->lfo = av_calloc(waves, sizeof(*s->lfo));
    return s->lfo && s->delay_last;
}

bool vde_flanger_wave(uint64_t input, uint64_t lower, uint64_t upper, uint64_t phase)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)input;
    FlangerContext *s = link->dst->priv;
    ff_generate_wave_table(s->wave_shape, AV_SAMPLE_FMT_FLT, s->lfo, s->lfo_length,
                           av_int2double(lower), av_int2double(upper), av_int2double(phase));
    return true;
}

bool vde_flanger_ring(uint64_t input, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)input;
    FlangerContext *s = link->dst->priv;
    *status = av_samples_alloc_array_and_samples(&s->delay_buffer, NULL,
                                                 link->ch_layout.nb_channels, s->max_samples,
                                                 link->format, 0);
    return true;
}

static int config_input(AVFilterLink *link)
{
    FlangerContext *s = link->dst->priv;
    uint64_t status;
    if (!vive_flanger_setup((uintptr_t)link, link->sample_rate, link->ch_layout.nb_channels,
                            av_double2int(s->delay_min), av_double2int(s->delay_depth),
                            av_double2int(s->speed), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static bool flanger_plane(AVFilterLink *link, AVFrame *in, AVFrame *out, unsigned channel,
                          uint64_t phase, uint64_t head, uint64_t *next_phase, uint64_t *next_head)
{
    FlangerContext *s = link->dst->priv;
    size_t bytes = (size_t)in->nb_samples * sizeof(double);
    uint64_t history;
    const uint8_t *src = in == out ? NULL : in->extended_data[channel];
    if (!vive_flanger_row(src, src ? bytes : 0, out->extended_data[channel], bytes,
                          s->delay_buffer[channel], (size_t)s->max_samples * sizeof(double),
                          (uint8_t *)s->lfo, (size_t)s->lfo_length * sizeof(float),
                          channel, av_double2int(s->channel_phase), s->interpolation,
                          av_double2int(s->in_gain), av_double2int(s->delay_gain), av_double2int(s->feedback_gain),
                          phase, head, av_double2int(s->delay_last[channel]), HAVE_BIGENDIAN,
                          next_phase, next_head, &history))
        return false;
    s->delay_last[channel] = av_int2double(history);
    return true;
}

static void flanger_commit(AVFilterLink *link, AVFrame *in, uint64_t phase, uint64_t head)
{
    FlangerContext *s = link->dst->priv;
    s->lfo_pos = phase;
    s->delay_buf_pos = head;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    static const ViveDelayFrameOps ops = { flanger_plane, flanger_commit };
    FlangerContext *s = link->dst->priv;
    return ff_vive_delay_frame(link, in, in->ch_layout.nb_channels, s->lfo_pos, s->delay_buf_pos, &ops);
}
