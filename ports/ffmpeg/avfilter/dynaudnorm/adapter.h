/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "samples_adapter.h"

bool vdyn_set_size(uint64_t raw, uint64_t size) { vdyn_state(raw)->filter_size = size; return true; }
bool vdyn_size_warning(uint64_t raw, uint64_t size)
{
    av_log(vdyn_ctx(raw), AV_LOG_WARNING, "filter size %d is invalid. Changing to an odd value.\n", (int)size);
    return true;
}
bool vdyn_log_length(uint64_t raw, uint64_t length)
{
    av_log(vdyn_ctx(raw), AV_LOG_DEBUG, "frame len %d\n", (int)length);
    return true;
}
bool vdyn_dispose(uint64_t raw)
{
    DynamicAudioNormalizerContext *s = vdyn_state(raw);
    av_freep(&s->history);
    av_channel_layout_uninit(&s->ch_layout);
    ff_bufqueue_discard_all(&s->queue);
    av_frame_free(&s->window);
    av_expr_free(s->expr);
    s->expr = NULL;
    return true;
}
bool vdyn_alloc_channels(uint64_t raw, uint64_t channels, uint64_t span)
{
    DynamicAudioNormalizerContext *s = vdyn_state(raw);
    s->channels = channels;
    s->span = span;
    s->history = av_calloc(channels, span);
    return s->history != NULL;
}
bool vdyn_init_channels(uint64_t raw, uint64_t channels)
{
    DynamicAudioNormalizerContext *s = vdyn_state(raw);
    return vive_dyna_init_channels(s->history, s->channels * s->span, channels);
}
bool vdyn_alloc_window(uint64_t raw, uint64_t samples, uint64_t keep)
{
    DynamicAudioNormalizerContext *s = vdyn_state(raw);
    AVFrame *next = ff_get_audio_buffer(vdyn_ctx(raw)->outputs[0], samples);
    if (!next)
        return false;
    if (keep) {
        int ret = av_samples_copy(next->extended_data, s->window->extended_data, 0, 0, s->window->nb_samples,
                                  s->channels, next->format);
        if (ret < 0) {
            av_frame_free(&next);
            return false;
        }
    }
    av_frame_free(&s->window);
    s->window = next;
    return true;
}
bool vdyn_capacity(uint64_t raw, uint64_t *samples) { *samples = vdyn_state(raw)->window->nb_samples; return true; }
bool vdyn_parse_expression(uint64_t raw, uint64_t *status)
{
    DynamicAudioNormalizerContext *s = vdyn_state(raw);
    *status = av_expr_parse(&s->expr, s->expr_str, var_names, NULL, NULL, NULL, NULL, 0, vdyn_ctx(raw));
    return true;
}
bool vdyn_layout_copy(uint64_t raw, uint64_t *status)
{
    AVFilterContext *ctx = vdyn_ctx(raw);
    *status = av_channel_layout_copy(&vdyn_state(raw)->ch_layout, &ctx->inputs[0]->ch_layout);
    return true;
}
bool vdyn_layout_parse(uint64_t raw)
{
    DynamicAudioNormalizerContext *s = vdyn_state(raw);
    av_channel_layout_from_string(&s->ch_layout, s->channels_to_filter);
    return true;
}
bool vdyn_backward(uint64_t raw, uint64_t *status) { *status = ff_outlink_get_status(vdyn_ctx(raw)->outputs[0]); return true; }
bool vdyn_stop(uint64_t raw, uint64_t status) { ff_inlink_set_status(vdyn_ctx(raw)->inputs[0], status); return true; }
bool vdyn_queued(uint64_t raw, uint64_t *count) { *count = vdyn_state(raw)->queue.available; return true; }
bool vdyn_pop(uint64_t raw, uint64_t *handle, uint64_t *writable, uint64_t *count)
{
    AVFrame *f = ff_bufqueue_get(&vdyn_state(raw)->queue);
    *handle = (uintptr_t)f;
    *writable = av_frame_is_writable(f);
    *count = f->nb_samples;
    return true;
}
bool vdyn_consume(uint64_t raw, uint64_t samples, uint64_t *handle, uint64_t *writable,
                  uint64_t *count, uint64_t *status, uint64_t *enabled)
{
    AVFrame *f = NULL;
    *status = ff_inlink_consume_samples(vdyn_ctx(raw)->inputs[0], samples, samples, &f);
    *enabled = !vdyn_ctx(raw)->is_disabled;
    *handle = (uintptr_t)f;
    *writable = f && av_frame_is_writable(f);
    *count = f ? f->nb_samples : 0;
    return true;
}
bool vdyn_available(uint64_t raw, uint64_t samples, uint64_t *yes)
{
    *yes = ff_inlink_check_available_samples(vdyn_ctx(raw)->inputs[0], samples) > 0;
    return true;
}
bool vdyn_allocate(uint64_t raw, uint64_t samples, uint64_t *handle)
{
    AVFrame *f = ff_get_audio_buffer(vdyn_ctx(raw)->outputs[0], samples);
    *handle = (uintptr_t)f;
    return f != NULL;
}
bool vdyn_properties(uint64_t input, uint64_t output, uint64_t *status)
{
    *status = av_frame_copy_props(vdyn_frame(output), vdyn_frame(input));
    return true;
}
bool vdyn_copy(uint64_t input, uint64_t output, uint64_t *status)
{
    *status = av_frame_copy(vdyn_frame(output), vdyn_frame(input));
    return true;
}
bool vdyn_frame_pts(uint64_t frame, uint64_t *pts) { *pts = vdyn_frame(frame)->pts; return true; }
bool vdyn_submit(uint64_t raw, uint64_t frame, uint64_t *status)
{
    *status = ff_filter_frame(vdyn_ctx(raw)->outputs[0], vdyn_frame(frame));
    return true;
}
bool vdyn_release(uint64_t raw)
{
    AVFrame *f = vdyn_frame(raw);
    av_frame_free(&f);
    return true;
}
bool vdyn_queue(uint64_t raw, uint64_t frame)
{
    ff_bufqueue_add(vdyn_ctx(raw), &vdyn_state(raw)->queue, vdyn_frame(frame));
    return true;
}
bool vdyn_acknowledge(uint64_t raw, uint64_t *has, uint64_t *status)
{
    int code = 0;
    int64_t pts;
    *has = ff_inlink_acknowledge_status(vdyn_ctx(raw)->inputs[0], &code, &pts);
    *status = code;
    return true;
}
bool vdyn_finish(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vdyn_ctx(raw)->outputs[0], status, pts);
    return true;
}
bool vdyn_ready(uint64_t raw, uint64_t priority) { ff_filter_set_ready(vdyn_ctx(raw), priority); return true; }
bool vdyn_wanted(uint64_t raw, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vdyn_ctx(raw)->outputs[0]); return true; }
bool vdyn_request(uint64_t raw) { ff_inlink_request_frame(vdyn_ctx(raw)->inputs[0]); return true; }

typedef struct {
    AVFilterContext *ctx;
    const char *name, *arg;
    char *result;
    int length, flags;
} VDynCommand;
bool vdyn_command(uint64_t key, uint64_t *size, uint64_t *millis, uint64_t *overlap,
                  uint64_t *has_expr, uint64_t *status)
{
    VDynCommand *job = (VDynCommand *)(uintptr_t)key;
    DynamicAudioNormalizerContext *s = job->ctx->priv;
    *status = ff_filter_process_command(job->ctx, job->name, job->arg, job->result, job->length, job->flags);
    *size = s->filter_size;
    *millis = s->frame_len_msec;
    *overlap = av_double2int(s->overlap);
    *has_expr = s->expr_str != NULL;
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    DynamicAudioNormalizerContext *s = ctx->priv;
    return vive_dyna_init((uintptr_t)ctx, s->filter_size) ? 0 : AVERROR_BUG;
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    DynamicAudioNormalizerContext *s = ctx->priv;
    uint64_t code;
    bool ok = vive_dyna_config((uintptr_t)ctx, s->global, sizeof(s->global), s->weights, sizeof(s->weights),
                               s->enabled, sizeof(s->enabled), in->sample_rate, in->ch_layout.nb_channels,
                               s->frame_len_msec, s->filter_size, av_double2int(s->overlap),
                               s->expr_str != NULL, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    DynamicAudioNormalizerContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    uint64_t code;
    uint8_t opts[80];
    vdyn_options(s, opts);
    bool ok = vive_dyna_activate((uintptr_t)ctx, s->global, sizeof(s->global), s->weights, sizeof(s->weights),
                                 s->history, s->channels * s->span, s->enabled, sizeof(s->enabled), opts, sizeof(opts),
                                 (const uint8_t *)s->channels_to_filter, strlen(s->channels_to_filter), s->channels,
                                 out->sample_rate, out->time_base.num, out->time_base.den, ff_filter_get_nb_threads(ctx),
                                 AVERROR_EOF, AVERROR(ENOMEM), FFERROR_NOT_READY, &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *arg,
                           char *res, int len, int flags)
{
    DynamicAudioNormalizerContext *s = ctx->priv;
    VDynCommand job = { ctx, cmd, arg, res, len, flags };
    uint64_t code;
    bool ok = vive_dyna_command((uintptr_t)&job, (uintptr_t)ctx, s->global, sizeof(s->global),
                                s->weights, sizeof(s->weights), s->history, s->channels * s->span,
                                ctx->inputs[0]->sample_rate, s->channels, s->filter_size, AVERROR(ENOMEM), &code);
    return ok ? (int)(int64_t)code : AVERROR_BUG;
}
static av_cold void uninit(AVFilterContext *ctx) { vive_dyna_uninit((uintptr_t)ctx); }
