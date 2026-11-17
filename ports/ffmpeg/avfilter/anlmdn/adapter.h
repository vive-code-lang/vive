/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_ANLMDN_ADAPTER_H
#define VIVE_ANLMDN_ADAPTER_H
#include "anlmdn.h"
#include "distance_adapter.h"

typedef struct NlmJob {
    AVFilterContext *ctx;
    AVFrame *in, *out;
} NlmJob;
static NlmJob *van_job(uint64_t raw) { return (NlmJob *)(uintptr_t)raw; }
static AudioNLMeansContext *van_priv(uint64_t raw) { return van_job(raw)->ctx->priv; }
static AVFrame **van_plane(uint64_t raw, uint64_t index)
{
    return index ? &van_priv(raw)->window : &van_priv(raw)->cache;
}
bool van_plane_storage(uint64_t raw, uint64_t index, uint64_t count)
{
    AVFrame **place = van_plane(raw, index), *old = *place;
    if (old && old->nb_samples >= count) return true;
    AVFrame *frame = ff_get_audio_buffer(van_job(raw)->ctx->outputs[0], count);
    if (!frame) return false;
    if (old)
        av_samples_copy(frame->extended_data, old->extended_data, 0, 0, old->nb_samples,
                        frame->ch_layout.nb_channels, frame->format);
    av_frame_free(place);
    *place = frame;
    return true;
}
bool van_dimensions(uint64_t raw, uint64_t k, uint64_t s, uint64_t h, uint64_t n)
{
    AudioNLMeansContext *p = van_priv(raw);
    p->K = k; p->S = s; p->H = h; p->N = n;
    av_log(van_job(raw)->ctx, AV_LOG_DEBUG, "K:%d S:%d H:%d N:%d\n", p->K, p->S, p->H, p->N);
    return true;
}
bool van_weights(uint64_t raw, uint64_t smooth)
{
    AudioNLMeansContext *s = van_priv(raw);
    uint64_t scale;
    if (!vive_anlmdn_weights((uint8_t *)s->weight_lut, sizeof(s->weight_lut), smooth,
                             HAVE_BIGENDIAN, &scale)) return false;
    s->pdiff_lut_scale = av_int2float(scale);
    return true;
}
static int config_filter(AVFilterContext *ctx)
{
    NlmJob job = { .ctx = ctx };
    AudioNLMeansContext *s = ctx->priv;
    uint64_t code;
    return vive_anlmdn_config((uintptr_t)&job, s->pd, s->rd, ctx->outputs[0]->sample_rate,
                              av_float2int(s->m), &code) ? (int)code : AVERROR_BUG;
}
static int config_output(AVFilterLink *out)
{
    int status = config_filter(out->src);
    if (status < 0) return status;
    AudioNLMeansContext *s = out->src->priv;
    ff_anlmdn_init(&s->dsp);
    return 0;
}
static int filter_channel(AVFilterContext *ctx, void *arg, int ch, int jobs)
{
    NlmJob *job = arg;
    AudioNLMeansContext *s = ctx->priv;
    uint8_t *window = s->window->extended_data[ch], *cache = s->cache->extended_data[ch];
    size_t bytes = s->N * sizeof(float), input_n = job->in->nb_samples * sizeof(float);
    if (!vive_anlmdn_slide(job->in->extended_data[ch], input_n, window, bytes, s->H, s->N))
        return AVERROR_BUG;
    return vive_anlmdn_output(window, bytes, cache, 2 * s->S * sizeof(float),
                              (const uint8_t *)s->weight_lut, sizeof(s->weight_lut),
                              job->out->extended_data[ch], input_n, s->K, s->S, s->H,
                              av_float2int(s->a), av_float2int(s->m), av_float2int(s->pdiff_lut_scale),
                              s->om, ctx->is_disabled, vn_anlmdn_sse(), HAVE_BIGENDIAN) ? 0 : AVERROR_BUG;
}
bool van_backward(uint64_t raw, uint64_t *downstream)
{
    AVFilterContext *ctx = van_job(raw)->ctx;
    int status = ff_outlink_get_status(ctx->outputs[0]);
    if (status) ff_inlink_set_status(ctx->inputs[0], status);
    *downstream = status != 0;
    return true;
}
bool van_consume(uint64_t raw, uint64_t count, uint64_t *result)
{
    NlmJob *job = van_job(raw);
    *result = ff_inlink_consume_samples(job->ctx->inputs[0], count, count, &job->in);
    return true;
}
bool van_writable(uint64_t raw, uint64_t *yes)
{
    *yes = av_frame_is_writable(van_job(raw)->in);
    return true;
}
bool van_input_as_output(uint64_t raw) { van_job(raw)->out = van_job(raw)->in; return true; }
bool van_separate(uint64_t raw, uint64_t *valid)
{
    NlmJob *job = van_job(raw);
    job->out = ff_get_audio_buffer(job->ctx->outputs[0], job->in->nb_samples);
    if (job->out) job->out->pts = job->in->pts;
    *valid = job->out != NULL;
    return true;
}
bool van_discard(uint64_t raw) { av_frame_free(&van_job(raw)->in); return true; }
bool van_slice(uint64_t raw)
{
    NlmJob *job = van_job(raw);
    ff_filter_execute(job->ctx, filter_channel, job, NULL, job->in->ch_layout.nb_channels);
    return true;
}
bool van_send(uint64_t raw, uint64_t *status)
{
    NlmJob *job = van_job(raw);
    *status = ff_filter_frame(job->ctx->outputs[0], job->out);
    return true;
}
bool van_forward_status(uint64_t raw, uint64_t *ready)
{
    AVFilterContext *ctx = van_job(raw)->ctx;
    int code;
    int64_t pts;
    *ready = ff_inlink_acknowledge_status(ctx->inputs[0], &code, &pts);
    if (*ready) ff_outlink_set_status(ctx->outputs[0], code, pts);
    return true;
}
bool van_queued(uint64_t raw, uint64_t *count)
{
    *count = ff_inlink_queued_samples(van_job(raw)->ctx->inputs[0]);
    return true;
}
bool van_ready(uint64_t raw, uint64_t priority)
{
    ff_filter_set_ready(van_job(raw)->ctx, priority);
    return true;
}
bool van_wanted(uint64_t raw)
{
    AVFilterContext *ctx = van_job(raw)->ctx;
    if (ff_outlink_frame_wanted(ctx->outputs[0])) ff_inlink_request_frame(ctx->inputs[0]);
    return true;
}
bool van_release_plane(uint64_t raw, uint64_t index) { av_frame_free(van_plane(raw,index)); return true; }
static av_cold void uninit(AVFilterContext *ctx)
{
    NlmJob job = { .ctx = ctx };
    vive_anlmdn_release((uintptr_t)&job);
}
static int activate(AVFilterContext *ctx)
{
    AudioNLMeansContext *s = ctx->priv;
    NlmJob job = { .ctx = ctx };
    uint64_t ret;
    return vive_anlmdn_activate((uintptr_t)&job, s->H, &ret) ? (int)ret : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int len, int flags)
{
    int ret = ff_filter_process_command(ctx, cmd, args, res, len, flags);
    return ret < 0 ? ret : config_filter(ctx);
}
#endif
