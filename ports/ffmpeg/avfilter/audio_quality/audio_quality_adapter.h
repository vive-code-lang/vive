/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdatomic.h>
#include "audio_quality.h"
#include "quality_metrics.h"
#include "libavutil/intfloat.h"

static AVFilterContext *vqa_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static AudioSDRContext *vqa_stats(uint64_t h) { return vqa_ctx(h)->priv; }

bool vqa_downstream(uint64_t h, uint64_t *code)
{
    *code = ff_outlink_get_status(vqa_ctx(h)->outputs[0]);
    return true;
}

bool vqa_stop(uint64_t h, uint64_t index, uint64_t code)
{
    ff_inlink_set_status(vqa_ctx(h)->inputs[index], (int)(int64_t)code);
    return true;
}

bool vqa_state(uint64_t h, uint64_t index, uint64_t *queued, uint64_t *held)
{
    *queued = ff_inlink_queued_samples(vqa_ctx(h)->inputs[index]);
    *held = vqa_stats(h)->cache[index] != NULL;
    return true;
}

bool vqa_ack(uint64_t h, uint64_t index, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t stamp;
    if (!ff_inlink_acknowledge_status(vqa_ctx(h)->inputs[index], &status, &stamp))
        return false;
    *code = status;
    *pts = stamp;
    return true;
}

bool vqa_publish(uint64_t h, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(vqa_ctx(h)->outputs[0], (int)(int64_t)code, (int64_t)pts);
    return true;
}

bool vqa_wanted(uint64_t h, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(vqa_ctx(h)->outputs[0]);
    return true;
}

bool vqa_request(uint64_t h, uint64_t index)
{
    ff_inlink_request_frame(vqa_ctx(h)->inputs[index]);
    return true;
}

bool vqa_consume(uint64_t h, uint64_t index, uint64_t count, uint64_t *code)
{
    *code = ff_inlink_consume_samples(vqa_ctx(h)->inputs[index], count, count, &vqa_stats(h)->cache[index]);
    return true;
}

bool vqa_geometry(uint64_t h, uint64_t *disabled, uint64_t *channels, uint64_t *threads, uint64_t *total)
{
    AVFilterContext *ctx = vqa_ctx(h);
    *disabled = ctx->is_disabled;
    *channels = ctx->outputs[0]->ch_layout.nb_channels;
    *threads = ff_filter_get_nb_threads(ctx);
    *total = vqa_stats(h)->nb_samples;
    return true;
}

bool vqa_channel(uint64_t h, uint64_t index)
{
    AudioSDRContext *s = vqa_stats(h);
    AVFrame *u = s->cache[0], *v = s->cache[1];
    size_t width = s->width;
    return vive_quality_accumulate(u->extended_data[index], u->nb_samples * width,
                                   v->extended_data[index], v->nb_samples * width,
                                   s->chs[index].lanes, sizeof(s->chs[index].lanes),
                                   width, s->mode, HAVE_BIGENDIAN);
}

static int quality_job(AVFilterContext *ctx, void *arg, int job, int jobs)
{
    AudioSDRContext *s = ctx->priv;
    if (!vive_quality_slice((uintptr_t)ctx, job, jobs, s->cache[0]->ch_layout.nb_channels))
        atomic_store_explicit((atomic_int *)arg, 1, memory_order_relaxed);
    return 0;
}

bool vqa_execute(uint64_t h, uint64_t jobs)
{
    atomic_int failed = 0;
    int status = ff_filter_execute(vqa_ctx(h), quality_job, &failed, NULL, jobs);
    return status >= 0 && !atomic_load_explicit(&failed, memory_order_relaxed);
}

bool vqa_release(uint64_t h, uint64_t index)
{
    av_frame_free(&vqa_stats(h)->cache[index]);
    return true;
}

bool vqa_forward(uint64_t h, uint64_t total, uint64_t *code)
{
    AudioSDRContext *s = vqa_stats(h);
    AVFrame *frame = s->cache[0];
    s->cache[0] = NULL;
    s->nb_samples = total;
    *code = ff_filter_frame(vqa_ctx(h)->outputs[0], frame);
    return true;
}

bool vqa_allocate(uint64_t h, uint64_t channels)
{
    AudioSDRContext *s = vqa_stats(h);
    s->chs = av_calloc(channels, sizeof(*s->chs));
    return s->chs != NULL;
}

bool vqa_report(uint64_t h, uint64_t index)
{
    static const char *const names[] = { "SDR", "SI-SDR", "PSNR" };
    AudioSDRContext *s = vqa_stats(h);
    uint64_t value;
    if (!vive_quality_metric(s->chs[index].lanes, sizeof(s->chs[index].lanes), s->mode,
                             av_double2int(s->max), s->nb_samples, HAVE_BIGENDIAN, &value))
        return false;
    av_log(vqa_ctx(h), AV_LOG_INFO, "%s ch%d: %g dB\n", names[s->mode], (int)index, av_int2double(value));
    return true;
}

bool vqa_free_stats(uint64_t h)
{
    av_freep(&vqa_stats(h)->chs);
    return true;
}

static int config_output(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    AudioSDRContext *s = ctx->priv;
    AVFilterLink *in = ctx->inputs[0];
    uint64_t code;
    s->mode = !strcmp(ctx->filter->name, "asdr") ? 0 : !strcmp(ctx->filter->name, "asisdr") ? 1 : 2;
    s->width = av_get_bytes_per_sample(in->format);
    s->max = s->width == 4 ? FLT_MAX : DBL_MAX;
    if (!vive_quality_open((uintptr_t)ctx, out->ch_layout.nb_channels, AVERROR(ENOMEM), &code))
        return AVERROR_BUG;
    if (code == 0)
        s->channels = in->ch_layout.nb_channels;
    return (int)(int64_t)code;
}

static int activate(AVFilterContext *ctx)
{
    uint64_t code;
    return vive_quality_activate((uintptr_t)ctx, FFERROR_NOT_READY, AVERROR_BUG, &code)
           ? (int)(int64_t)code : AVERROR_BUG;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AudioSDRContext *s = ctx->priv;
    vive_quality_close((uintptr_t)ctx, s->channels);
}
