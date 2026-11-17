/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#include "subboost.h"

static AVFilterContext *vsb_ctx(uint64_t raw) { return (AVFilterContext *)(uintptr_t)raw; }
static AVFilterLink *vsb_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vsb_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vsb_history(uint64_t raw, uint64_t samples, uint64_t taps)
{
    AVFilterLink *link = vsb_ctx(raw)->inputs[0];
    ASubBoostContext *s = link->dst->priv;
    s->buffer = ff_get_audio_buffer(link, samples);
    s->w = ff_get_audio_buffer(link, taps);
    s->write_pos = av_calloc(link->ch_layout.nb_channels, sizeof(*s->write_pos));
    return s->buffer && s->w && s->write_pos;
}

bool vsb_coefficients(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vsb_ctx(raw);
    ASubBoostContext *s = ctx->priv;
    uint64_t samples;
    if (!vive_subboost_coefficients(s->coefficients, sizeof(s->coefficients),
                                    ctx->inputs[0]->sample_rate, av_double2int(s->cutoff),
                                    av_double2int(s->slope), av_double2int(s->delay), &samples))
        return false;
    s->buffer_samples = samples;
    *status = 0;
    return true;
}

bool vsb_option(uint64_t raw, uint64_t cmd, uint64_t arg, uint64_t res,
                uint64_t len, uint64_t flags, uint64_t *status)
{
    *status = ff_filter_process_command(vsb_ctx(raw), (const char *)(uintptr_t)cmd,
                                       (const char *)(uintptr_t)arg, (char *)(uintptr_t)res, len, flags);
    return true;
}

bool vsb_layout(uint64_t raw, uint64_t *status)
{
    AVFilterLink *link = vsb_link(raw);
    ASubBoostContext *s = link->dst->priv;
    *status = av_channel_layout_copy(&s->ch_layout, &link->ch_layout);
    return true;
}

bool vsb_select(uint64_t raw)
{
    ASubBoostContext *s = vsb_link(raw)->dst->priv;
    av_channel_layout_from_string(&s->ch_layout, s->ch_layout_str);
    return true;
}

bool vsb_output(uint64_t raw, uint64_t input, uint64_t *result)
{
    AVFrame *in = vsb_frame(input);
    AVFrame *out = ff_get_audio_buffer(vsb_link(raw)->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *result = (uintptr_t)out;
    return true;
}

bool vsb_free(uint64_t raw)
{
    AVFrame *frame = vsb_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vsb_send(uint64_t link, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vsb_link(link)->dst->outputs[0], vsb_frame(frame));
    return true;
}

typedef struct SubboostJob {
    AVFilterContext *ctx;
    AVFrame *in, *out;
    atomic_bool refused;
} SubboostJob;

bool vsb_plane(uint64_t raw, uint64_t channel)
{
    SubboostJob *job = (SubboostJob *)(uintptr_t)raw;
    AVFrame *in = job->in, *out = job->out;
    ASubBoostContext *s = job->ctx->priv;
    enum AVChannel id = av_channel_layout_channel_from_index(&in->ch_layout, channel);
    const uint8_t *src = in == out ? NULL : in->extended_data[channel];
    size_t bytes = (size_t)in->nb_samples * sizeof(double);
    uint64_t cursor;
    if (!vive_subboost_samples(src, src ? bytes : 0, s->coefficients, sizeof(s->coefficients),
                               out->extended_data[channel], bytes, s->buffer->extended_data[channel],
                               s->buffer->linesize[0], s->w->extended_data[channel], 3 * sizeof(double),
                               s->write_pos[channel], s->buffer_samples,
                               av_channel_layout_index_from_channel(&s->ch_layout, id) < 0,
                               job->ctx->is_disabled, av_double2int(s->dry_gain), av_double2int(s->wet_gain),
                               av_double2int(s->decay), av_double2int(s->feedback),
                               av_double2int(s->max_boost), HAVE_BIGENDIAN, &cursor))
        return false;
    s->write_pos[channel] = cursor;
    return true;
}

static int subboost_slice(AVFilterContext *ctx, void *arg, int slice, int slices)
{
    SubboostJob *job = arg;
    if (vive_subboost_slice((uintptr_t)job, job->in->ch_layout.nb_channels, slice, slices))
        return 0;
    atomic_store_explicit(&job->refused, true, memory_order_relaxed);
    return AVERROR_BUG;
}

bool vsb_apply(uint64_t link, uint64_t input, uint64_t output)
{
    AVFilterContext *ctx = vsb_link(link)->dst;
    SubboostJob job = { .ctx = ctx, .in = vsb_frame(input), .out = vsb_frame(output), .refused = false };
    int slices = FFMIN(job.in->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx));
    return ff_filter_execute(ctx, subboost_slice, &job, NULL, slices) >= 0 &&
           !atomic_load_explicit(&job.refused, memory_order_relaxed);
}

static int config_input(AVFilterLink *link)
{
    uint64_t status;
    return vive_subboost_setup((uintptr_t)link->dst, link->sample_rate, AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    ASubBoostContext *s = link->dst->priv;
    uint64_t status;
    return vive_subboost_frame((const uint8_t *)s->ch_layout_str, strlen(s->ch_layout_str),
                               (uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in), AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static int process_command(AVFilterContext *ctx, const char *cmd, const char *arg,
                           char *res, int size, int flags)
{
    uint64_t status;
    return vive_subboost_command((uintptr_t)ctx, (uintptr_t)cmd, (uintptr_t)arg, (uintptr_t)res,
                                 size, flags, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
