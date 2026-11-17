/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* libswresample/swresample_frame.c, Luca Barbato and Michael Niedermayer, 2014. */
#include "swr_frame_vive.h"

static SwrContext *swrf_context(uint64_t raw) { return (SwrContext *)(uintptr_t)raw; }
static AVFrame *swrf_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }
static AVChannelLayout *swrf_layout(uint64_t raw) { return (AVChannelLayout *)(uintptr_t)raw; }

bool ff_swrf_close(uint64_t ctx)
{
    swr_close(swrf_context(ctx));
    return true;
}

bool ff_swrf_initialized(uint64_t ctx, uint64_t *yes)
{
    *yes = swr_is_initialized(swrf_context(ctx));
    return true;
}

bool ff_swrf_init(uint64_t ctx, uint64_t *rc)
{
    *rc = swr_init(swrf_context(ctx));
    return true;
}

bool ff_swrf_copy_layout(uint64_t scratch, uint64_t frame, uint64_t *rc)
{
    *rc = av_channel_layout_copy(swrf_layout(scratch), &swrf_frame(frame)->ch_layout);
    return true;
}

bool ff_swrf_release_layout(uint64_t scratch)
{
    av_channel_layout_uninit(swrf_layout(scratch));
    return true;
}

bool ff_swrf_set_layout(uint64_t ctx, uint64_t direction, uint64_t scratch, uint64_t *rc)
{
    *rc = av_opt_set_chlayout(swrf_context(ctx), direction ? "ochl" : "ichl", swrf_layout(scratch), 0);
    return true;
}

bool ff_swrf_set_number(uint64_t ctx, uint64_t option, uint64_t value, uint64_t *rc)
{
    static const char *const names[] = { "isf", "isr", "osf", "osr" };
    *rc = av_opt_set_int(swrf_context(ctx), names[option], (int64_t)value, 0);
    return true;
}

bool ff_swrf_config_error(uint64_t ctx)
{
    av_log(swrf_context(ctx), AV_LOG_ERROR, "Failed to set option\n");
    return true;
}

bool ff_swrf_format(uint64_t frame, uint64_t *format, uint64_t *rate)
{
    const AVFrame *f = swrf_frame(frame);
    *format = f->format;
    *rate = f->sample_rate;
    return true;
}

bool ff_swrf_current(uint64_t ctx, uint64_t direction, uint64_t scratch,
                     uint64_t *different, uint64_t *format, uint64_t *rate)
{
    SwrContext *s = swrf_context(ctx);
    const AVChannelLayout *actual = direction ? &s->out_ch_layout : &s->in_ch_layout;
    *different = av_channel_layout_compare(actual, swrf_layout(scratch));
    *format = direction ? s->out_sample_fmt : s->in_sample_fmt;
    *rate = direction ? s->out_sample_rate : s->in_sample_rate;
    return true;
}

bool ff_swrf_rates(uint64_t ctx, uint64_t *in_rate, uint64_t *out_rate)
{
    SwrContext *s = swrf_context(ctx);
    *in_rate = s->in_sample_rate;
    *out_rate = s->out_sample_rate;
    return true;
}

bool ff_swrf_view(uint64_t frame, uint64_t *data, uint64_t *samples)
{
    const AVFrame *f = swrf_frame(frame);
    *data = (uintptr_t)f->extended_data;
    *samples = f->nb_samples;
    return true;
}

bool ff_swrf_storage(uint64_t frame, uint64_t *bytes, uint64_t *unit, uint64_t *planar, uint64_t *channels)
{
    const AVFrame *f = swrf_frame(frame);
    *bytes = f->linesize[0];
    *unit = av_get_bytes_per_sample(f->format);
    *planar = av_sample_fmt_is_planar(f->format);
    *channels = f->ch_layout.nb_channels;
    return true;
}

bool ff_swrf_set_samples(uint64_t frame, uint64_t samples)
{
    swrf_frame(frame)->nb_samples = (int)samples;
    return true;
}

bool ff_swrf_delay(uint64_t ctx, uint64_t rate, uint64_t *queued)
{
    *queued = swr_get_delay(swrf_context(ctx), (int64_t)rate);
    return true;
}

bool ff_swrf_allocate(uint64_t frame, uint64_t *rc)
{
    *rc = av_frame_get_buffer(swrf_frame(frame), 0);
    return true;
}

bool ff_swrf_convert(uint64_t ctx, uint64_t output, uint64_t capacity, uint64_t input, uint64_t count,
                     uint64_t *rc)
{
    *rc = swr_convert(swrf_context(ctx), (uint8_t **)(uintptr_t)output, (int)capacity,
                      (const uint8_t **)(uintptr_t)input, (int)count);
    return true;
}

int swr_config_frame(SwrContext *s, const AVFrame *out, const AVFrame *in)
{
    AVChannelLayout scratch = { 0 };
    uint64_t rc;
    return vive_swr_frame_config((uintptr_t)s, (uintptr_t)out, (uintptr_t)in, (uintptr_t)&scratch, &rc)
         ? (int)rc : AVERROR_BUG;
}

int swr_convert_frame(SwrContext *s, AVFrame *out, const AVFrame *in)
{
    AVChannelLayout scratch = { 0 };
    uint64_t rc;
    return vive_swr_frame_convert((uintptr_t)s, (uintptr_t)out, (uintptr_t)in, (uintptr_t)&scratch,
                                  AVERROR_INPUT_CHANGED, AVERROR_OUTPUT_CHANGED, &rc)
         ? (int)rc : AVERROR_BUG;
}
