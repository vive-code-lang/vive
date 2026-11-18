/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <delay_modulation.h>
#include "libavutil/intfloat.h"

static int init(AVFilterContext *ctx)
{
    AudioPhaserContext *s = ctx->priv;
    uint64_t warnings;
    if (!vive_phaser_warnings(av_double2int(s->in_gain), av_double2int(s->out_gain),
                              av_double2int(s->decay), &warnings))
        return AVERROR_BUG;
    if (warnings & 1)
        av_log(ctx, AV_LOG_WARNING, "in_gain may cause clipping\n");
    if (warnings & 2)
        av_log(ctx, AV_LOG_WARNING, "out_gain may cause clipping\n");
    return 0;
}

bool vde_phaser_allocate(uint64_t input, uint64_t delays, uint64_t waves, uint64_t channels)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)input;
    AudioPhaserContext *s = link->dst->priv;
    s->delay_buffer_length = delays;
    s->modulation_buffer_length = waves;
    s->delay_buffer = av_calloc(delays, channels * sizeof(*s->delay_buffer));
    s->modulation_buffer = av_malloc_array(waves, sizeof(*s->modulation_buffer));
    return s->delay_buffer && s->modulation_buffer;
}

bool vde_phaser_wave(uint64_t input, uint64_t low, uint64_t high, uint64_t phase)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)input;
    AudioPhaserContext *s = link->dst->priv;
    ff_generate_wave_table(s->type, AV_SAMPLE_FMT_S32, s->modulation_buffer,
                           s->modulation_buffer_length, av_int2double(low), av_int2double(high), av_int2double(phase));
    s->delay_pos = s->modulation_pos = 0;
    return true;
}

static int config_output(AVFilterLink *outlink)
{
    AVFilterLink *in = outlink->src->inputs[0];
    AudioPhaserContext *s = outlink->src->priv;
    uint64_t status;
    if (!vive_phaser_setup((uintptr_t)in, in->sample_rate, in->ch_layout.nb_channels,
                           av_double2int(s->delay), av_double2int(s->speed),
                           AVERROR(EINVAL), AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    if ((int)(int64_t)status == AVERROR(EINVAL))
        av_log(outlink->src, AV_LOG_ERROR, "delay is too small\n");
    return (int)(int64_t)status;
}

static bool phaser_plane(AVFilterLink *link, AVFrame *in, AVFrame *out, unsigned channel,
                         uint64_t phase, uint64_t head, uint64_t *next_phase, uint64_t *next_head)
{
    static const unsigned formats[] = {
        [AV_SAMPLE_FMT_S16] = 0, [AV_SAMPLE_FMT_S32] = 1,
        [AV_SAMPLE_FMT_FLT] = 2, [AV_SAMPLE_FMT_DBL] = 3,
    };
    AudioPhaserContext *s = link->dst->priv;
    unsigned lanes = av_sample_fmt_is_planar(in->format) ? 1 : in->ch_layout.nb_channels;
    size_t n = (size_t)in->nb_samples * lanes * av_get_bytes_per_sample(in->format);
    size_t ring_size = (size_t)s->delay_buffer_length * lanes;
    uint8_t *ring = (uint8_t *)(s->delay_buffer + channel * ring_size);
    const uint8_t *src = in == out ? NULL : in->extended_data[channel];
    return vive_phaser_row(src, src ? n : 0, out->extended_data[channel], n, ring,
                           ring_size * sizeof(double), (uint8_t *)s->modulation_buffer,
                           (size_t)s->modulation_buffer_length * sizeof(int32_t),
                           lanes, formats[av_get_packed_sample_fmt(in->format)],
                           av_double2int(s->in_gain), av_double2int(s->out_gain), av_double2int(s->decay),
                           phase, head, HAVE_BIGENDIAN, next_phase, next_head);
}

static void phaser_commit(AVFilterLink *link, AVFrame *in, uint64_t phase, uint64_t head)
{
    AudioPhaserContext *s = link->dst->priv;
    s->modulation_pos = phase;
    s->delay_pos = head;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    static const ViveDelayFrameOps ops = { phaser_plane, phaser_commit };
    AudioPhaserContext *s = link->dst->priv;
    unsigned planes = av_sample_fmt_is_planar(in->format) ? in->ch_layout.nb_channels : 1;
    return ff_vive_delay_frame(link, in, planes, s->modulation_pos, s->delay_pos, &ops);
}
