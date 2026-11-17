/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "astats.h"
#include "libavutil/intfloat.h"

typedef struct AstatsCall {
    AVFilterContext *ctx;
    AVFrame *frame;
    atomic_int failed;
} AstatsCall;

static AstatsCall *astats_call(uint64_t job)
{
    return (AstatsCall *)(uintptr_t)job;
}

#include "report_adapter.h"

bool vst_llrint(uint64_t bits, uint64_t *result)
{
    *result = (uint64_t)llrint(av_int2double(bits));
    return true;
}

static void free_channels(AstatsBuffers **owned, int count)
{
    AstatsBuffers *rings = *owned;
    if (rings)
        for (int i = 0; i < count; i++) {
            av_free(rings[i].history);
            av_free(rings[i].maxima);
        }
    av_freep(owned);
}

bool vst_reset_channel(uint64_t job, uint64_t channel)
{
    AudioStatsContext *s = astats_call(job)->ctx->priv;
    size_t length = s->tc_samples * sizeof(uint64_t);
    return vive_astats_reset(s->storage + channel * s->channel_bytes, s->channel_bytes,
                             s->rings[channel].history, length, s->rings[channel].maxima, length,
                             s->tc_samples);
}

static int config_output(AVFilterLink *link)
{
    AudioStatsContext *s = link->src->priv;
    static const uint8_t kinds[] = {
        [AV_SAMPLE_FMT_S16] = 0, [AV_SAMPLE_FMT_S32] = 1, [AV_SAMPLE_FMT_S64] = 2,
        [AV_SAMPLE_FMT_FLT] = 3, [AV_SAMPLE_FMT_DBL] = 4,
    };
    uint64_t window, multiplier, stride;
    uint8_t *storage;
    AstatsBuffers *rings;
    AstatsCall call = { .ctx = link->src };
    int channels = link->ch_layout.nb_channels;
    if (!vive_astats_config(av_double2int(s->time_constant), link->sample_rate, &window, &multiplier, &stride))
        return AVERROR_BUG;
    if (window > SIZE_MAX / sizeof(uint64_t))
        return AVERROR(ENOMEM);
    storage = av_calloc(channels, stride);
    if (!storage)
        return AVERROR(ENOMEM);
    rings = av_calloc(channels, sizeof(*rings));
    if (!rings)
        goto no_memory;
    for (int i = 0; i < channels; i++) {
        rings[i].history = av_calloc(window, sizeof(uint64_t));
        rings[i].maxima = av_malloc_array(window, sizeof(uint64_t));
        if (!rings[i].history || !rings[i].maxima)
            goto no_memory;
    }
    free_channels(&s->rings, s->nb_channels);
    av_free(s->storage);
    s->rings = rings;
    s->storage = storage;
    s->tc_samples = window;
    s->channel_bytes = stride;
    s->mult = av_int2double(multiplier);
    s->nb_channels = link->ch_layout.nb_channels;
    s->nb_frames = 0;
    s->sample_kind = kinds[av_get_packed_sample_fmt(link->format)];
    s->maxbitdepth = av_get_bytes_per_sample(link->format) * 8;
    return vive_astats_reset_graph((uintptr_t)&call, channels) ? 0 : AVERROR_BUG;
no_memory:
    free_channels(&rings, channels);
    av_free(storage);
    return AVERROR(ENOMEM);
}

bool vst_progress(uint64_t job, uint64_t used, uint64_t frames)
{
    AudioStatsContext *s = astats_call(job)->ctx->priv;
    s->used = used;
    s->nb_frames = frames;
    return true;
}

bool vst_visit_channel(uint64_t job, uint64_t channel)
{
    AstatsCall *call = astats_call(job);
    AudioStatsContext *s = call->ctx->priv;
    const AVFrame *f = call->frame;
    size_t width = s->maxbitdepth / 8;
    int planar = av_sample_fmt_is_planar(f->format);
    size_t step = width * (planar ? 1 : s->nb_channels);
    const uint8_t *plane = f->extended_data[planar ? channel : 0];
    return vive_astats_samples(plane, step * f->nb_samples,
                               s->storage + channel * s->channel_bytes, s->channel_bytes,
                               s->rings[channel].history, s->tc_samples * sizeof(uint64_t),
                               s->rings[channel].maxima, s->tc_samples * sizeof(uint64_t),
                               planar ? 0 : channel * width, step, f->nb_samples, s->sample_kind,
                               s->tc_samples, av_double2int(s->mult),
                               (uint32_t)(s->measure_overall | s->measure_perchannel), HAVE_BIGENDIAN);
}

static int astats_worker(AVFilterContext *ctx, void *opaque, int job, int jobs)
{
    AstatsCall *call = opaque;
    const AudioStatsContext *s = ctx->priv;
    if (vive_astats_slice((uintptr_t)call, job, jobs, s->nb_channels))
        return 0;
    atomic_store_explicit(&call->failed, 1, memory_order_relaxed);
    return AVERROR_BUG;
}

bool vst_execute(uint64_t job, uint64_t jobs)
{
    AstatsCall *call = astats_call(job);
    int ret = ff_filter_execute(call->ctx, astats_worker, call, NULL, jobs);
    return ret >= 0 && !atomic_load_explicit(&call->failed, memory_order_relaxed);
}

static bool astats_report_to(AstatsCall *call, unsigned mode)
{
    AudioStatsContext *s = call->ctx->priv;
    uint8_t totals[320] = {0};
    return vive_astats_report((uintptr_t)call, s->storage, s->nb_channels * s->channel_bytes,
                              totals, sizeof(totals), s->nb_channels, s->maxbitdepth, s->sample_kind >= 3,
                              s->used, s->tc_samples, (uint32_t)s->measure_perchannel,
                              (uint32_t)s->measure_overall, mode);
}

bool vst_metadata(uint64_t job)
{
    return astats_report_to(astats_call(job), 0);
}

bool vst_release(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool vst_send(uint64_t job, uint64_t raw, uint64_t *status)
{
    *status = ff_filter_frame(astats_call(job)->ctx->outputs[0], (AVFrame *)(uintptr_t)raw);
    return true;
}

static int filter_frame(AVFilterLink *link, AVFrame *frame)
{
    AstatsCall call = { .ctx = link->dst, .frame = frame };
    AudioStatsContext *s = link->dst->priv;
    uint64_t status;
    atomic_init(&call.failed, 0);
    if (!vive_astats_frame((uintptr_t)&call, (uintptr_t)frame, s->nb_channels,
                           ff_filter_get_nb_threads(link->dst), frame->nb_samples,
                           s->reset_count, s->nb_frames, s->used, s->metadata, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AudioStatsContext *s = ctx->priv;
    if (s->storage) {
        AstatsCall call = { .ctx = ctx };
        astats_report_to(&call, 1);
        free_channels(&s->rings, s->nb_channels);
        av_freep(&s->storage);
    }
}
