/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "crystalizer.h"
#include "libavutil/intfloat.h"

typedef struct CrystalJob {
    AVFrame *in, *out, *history;
    int planes;
    size_t history_bytes;
    uint64_t level, clip;
    ViveCrystalRow *row;
    atomic_bool refused;
} CrystalJob;

static AVFilterLink *vcr_link(uint64_t link) { return (AVFilterLink *)(uintptr_t)link; }
static AVFrame *vcr_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vcr_history(uint64_t link)
{
    AVFilterLink *in = vcr_link(link);
    CrystalizerContext *s = in->dst->priv;
    s->prev = ff_get_audio_buffer(in, 1);
    return s->prev != NULL;
}

bool vcr_output(uint64_t link, uint64_t input, uint64_t *raw)
{
    AVFrame *in = vcr_frame(input);
    AVFrame *out = ff_get_audio_buffer(vcr_link(link)->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *raw = (uintptr_t)out;
    return true;
}

bool vcr_release(uint64_t raw)
{
    AVFrame *frame = vcr_frame(raw);
    av_frame_free(&frame);
    return true;
}

bool vcr_send(uint64_t link, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(vcr_link(link)->dst->outputs[0], vcr_frame(raw));
    return true;
}

bool vcr_plane(uint64_t raw, uint64_t plane)
{
    CrystalJob *job = (CrystalJob *)(uintptr_t)raw;
    const uint8_t *src = job->in == job->out ? NULL : job->in->extended_data[plane];
    size_t bytes = job->history_bytes * job->in->nb_samples;
    return job->row(src, src ? bytes : 0, job->out->extended_data[plane], bytes,
                    job->history->extended_data[plane], job->history_bytes,
                    job->level, job->clip, HAVE_BIGENDIAN);
}

static int crystalizer_slice(AVFilterContext *ctx, void *arg, int slice, int slices)
{
    CrystalJob *job = arg;
    if (vive_crystalizer_slice((uintptr_t)job, job->planes, slice, slices))
        return 0;
    atomic_store_explicit(&job->refused, true, memory_order_relaxed);
    return AVERROR_BUG;
}

bool vcr_transform(uint64_t link, uint64_t input, uint64_t output, uint64_t level, uint64_t clip)
{
    AVFilterContext *ctx = vcr_link(link)->dst;
    CrystalizerContext *s = ctx->priv;
    AVFrame *in = vcr_frame(input);
    int planar = av_sample_fmt_is_planar(in->format);
    int channels = in->ch_layout.nb_channels;
    int width = av_get_bytes_per_sample(in->format);
    CrystalJob job = { .in = in, .out = vcr_frame(output), .history = s->prev,
                       .planes = planar ? channels : 1,
                       .history_bytes = (size_t)width * (planar ? 1 : channels),
                       .level = level, .clip = clip,
                       .row = width == 4 ? vive_crystalizer_f32 : vive_crystalizer_f64,
                       .refused = false };
    return ff_filter_execute(ctx, crystalizer_slice, &job, NULL,
                             FFMIN(job.planes, ff_filter_get_nb_threads(ctx))) >= 0 &&
           !atomic_load_explicit(&job.refused, memory_order_relaxed);
}

static int filter_frame(AVFilterLink *inlink, AVFrame *in)
{
    CrystalizerContext *s = inlink->dst->priv;
    uint64_t status;
    if (!vive_crystalizer_frame((uintptr_t)inlink, (uintptr_t)in, s->prev != NULL,
                                av_frame_is_writable(in), inlink->dst->is_disabled,
                                av_float2int(s->mult), s->clip, AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}
