/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/intfloat.h"
#include "vive_denorm.h"

typedef struct {
    AVFrame *input, *output;
    size_t width;
    uint64_t phase, level;
    int type;
} VDenormJob;

static AVFilterLink *vden_link(uint64_t raw) { return (AVFilterLink *)(uintptr_t)raw; }
static AVFrame *vden_frame(uint64_t raw)     { return (AVFrame *)(uintptr_t)raw; }

bool vden_exp(uint64_t arg, uint64_t *bits)
{
    *bits = av_double2int(exp(av_int2double(arg)));
    return true;
}

bool vden_allocate(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *out = ff_get_audio_buffer(vden_link(link)->dst->outputs[0], vden_frame(input)->nb_samples);
    *raw = (uintptr_t)out;
    return out != NULL;
}

bool vden_copy_props(uint64_t input, uint64_t output)
{
    av_frame_copy_props(vden_frame(output), vden_frame(input));
    return true;
}

bool vden_channel(uint64_t row, uint64_t channel)
{
    VDenormJob *job = (VDenormJob *)(uintptr_t)row;
    const uint8_t *src = job->input->extended_data[channel];
    uint8_t *dst = job->output->extended_data[channel];
    size_t bytes = job->width * job->input->nb_samples;
    return vive_denorm_row(src == dst ? NULL : src, src == dst ? 0 : bytes,
                           dst, bytes, job->width, job->level, job->phase, job->type, HAVE_BIGENDIAN);
}

static int denorm_worker(AVFilterContext *ctx, void *row, int id, int jobs)
{
    VDenormJob *job = row;
    return vive_denorm_slice((uintptr_t)job, job->input->ch_layout.nb_channels, id, jobs) ? 0 : AVERROR_BUG;
}

bool vden_execute(uint64_t link, uint64_t input, uint64_t output, uint64_t jobs, uint64_t level)
{
    AVFilterContext *ctx = vden_link(link)->dst;
    ADenormContext *s = ctx->priv;
    AVFrame *in = vden_frame(input);
    VDenormJob job = { in, vden_frame(output), av_get_bytes_per_sample(in->format),
                       s->in_samples, level, s->type };
    return ff_filter_execute(ctx, denorm_worker, &job, NULL, jobs) >= 0;
}

bool vden_advance(uint64_t link, uint64_t samples)
{
    ADenormContext *s = vden_link(link)->dst->priv;
    s->in_samples = samples;
    return true;
}

bool vden_release(uint64_t raw)
{
    AVFrame *frame = vden_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vden_submit(uint64_t link, uint64_t raw, uint64_t *code)
{
    *code = ff_filter_frame(vden_link(link)->dst->outputs[0], vden_frame(raw));
    return true;
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    AVFilterContext *ctx = inlink->dst;
    ADenormContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_denorm_frame((uintptr_t)inlink, (uintptr_t)in, av_frame_is_writable(in),
                                inlink->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx),
                                s->in_samples, in->nb_samples, av_double2int(s->level_db),
                                AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
