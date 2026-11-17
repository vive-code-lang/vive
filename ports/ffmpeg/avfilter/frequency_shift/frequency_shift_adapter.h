/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "libavutil/intfloat.h"
#include "frequency_shift.h"

typedef struct ShiftJob {
    AVFilterLink *link;
    AVFrame *in, *out;
    atomic_bool failed;
} ShiftJob;

bool vfs_taps(uint64_t raw, uint64_t order, uint64_t rate)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AFreqShift *s = link->dst->priv;
    if (!vive_shift_coefficients((uint8_t *)s->cd, sizeof(s->cd), (uint8_t *)s->cf,
                                 sizeof(s->cf), order, rate, HAVE_BIGENDIAN))
        return false;
    s->old_nb_coeffs = order;
    return true;
}

bool vfs_history(uint64_t raw)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AFreqShift *s = link->dst->priv;
    AVFrame *history = ff_get_audio_buffer(link, 4 * MAX_NB_COEFFS * 2);
    if (!history)
        return false;
    av_frame_free(&s->history);
    s->history = history;
    return true;
}

static int prepare(AVFilterLink *link, int configure)
{
    AFreqShift *s = link->dst->priv;
    uint64_t status;
    return vive_shift_prepare((uintptr_t)link, s->nb_coeffs, s->old_nb_coeffs, link->sample_rate,
                              configure, AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static int config_input(AVFilterLink *link)
{
    AFreqShift *s = link->dst->priv;
    s->frequency = !strcmp(link->dst->filter->name, "afreqshift");
    return prepare(link, 1);
}

bool vfs_plane(uint64_t raw, uint64_t channel)
{
    ShiftJob *job = (ShiftJob *)(uintptr_t)raw;
    AFreqShift *s = job->link->dst->priv;
    const bool wide = job->in->format == AV_SAMPLE_FMT_DBLP;
    ShiftPlane *process = wide ? vive_shift_f64 : vive_shift_f32;
    const size_t width = wide ? sizeof(double) : sizeof(float);
    const size_t bytes = (size_t)job->in->nb_samples * width;
    const bool copy = job->in != job->out;
    return process(copy ? job->in->extended_data[channel] : NULL, copy ? bytes : 0,
                   wide ? (uint8_t *)s->cd : (uint8_t *)s->cf, width * s->nb_coeffs * 2,
                   job->out->extended_data[channel], bytes, s->history->extended_data[channel],
                   width * s->history->nb_samples, s->nb_coeffs, s->frequency, job->in->sample_rate,
                   s->in_samples, av_double2int(s->shift), av_double2int(s->level), HAVE_BIGENDIAN);
}

static int filter_channels(AVFilterContext *ctx, void *arg, int slice, int count)
{
    ShiftJob *job = arg;
    if (!vive_shift_slice((uintptr_t)job, job->in->ch_layout.nb_channels, slice, count))
        atomic_store(&job->failed, true);
    return 0;
}

bool vfs_execute(uint64_t raw)
{
    ShiftJob *job = (ShiftJob *)(uintptr_t)raw;
    AVFilterContext *ctx = job->link->dst;
    ff_filter_execute(ctx, filter_channels, job, NULL,
                      FFMIN(job->in->ch_layout.nb_channels, ff_filter_get_nb_threads(ctx)));
    return !atomic_load(&job->failed);
}

bool vfs_render(uint64_t raw, uint64_t input, uint64_t output)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AFreqShift *s = link->dst->priv;
    ShiftJob job = { .link = link, .in = (AVFrame *)(uintptr_t)input, .out = (AVFrame *)(uintptr_t)output };
    uint64_t next;
    atomic_init(&job.failed, false);
    if (!vive_shift_process((uintptr_t)&job, s->in_samples, job.in->nb_samples, &next))
        return false;
    s->in_samples = next;
    return true;
}

bool vfs_output(uint64_t raw, uint64_t input, uint64_t *output)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    AVFrame *in = (AVFrame *)(uintptr_t)input;
    AVFrame *out = ff_get_audio_buffer(link->dst->outputs[0], in->nb_samples);
    if (!out)
        return false;
    av_frame_copy_props(out, in);
    *output = (uintptr_t)out;
    return true;
}

bool vfs_free(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vfs_send(uint64_t raw, uint64_t frame, uint64_t *status)
{
    AVFilterLink *link = (AVFilterLink *)(uintptr_t)raw;
    *status = ff_filter_frame(link->dst->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *in)
{
    uint64_t status;
    int ret = prepare(link, 0);
    if (ret < 0) {
        av_frame_free(&in);
        return ret;
    }
    return vive_shift_frame((uintptr_t)link, (uintptr_t)in, av_frame_is_writable(in),
                            AVERROR(ENOMEM), &status) ? (int)(int64_t)status : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AFreqShift *s = ctx->priv;
    av_frame_free(&s->history);
}
