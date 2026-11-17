/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_RUBBERBAND_ADAPTER_H
#define VIVE_RUBBERBAND_ADAPTER_H
#include "rubberband_host.h"
#include "libavutil/intfloat.h"

static inline AVFilterContext *vrb_ctx(uint64_t h) { return (AVFilterContext *)(uintptr_t)h; }
static inline RubberBandState vrb_sdk(uint64_t h) { return (RubberBandState)(uintptr_t)h; }
static inline AVFrame *vrb_frame(uint64_t h) { return (AVFrame *)(uintptr_t)h; }

bool vrb_new(uint64_t rate, uint64_t channels, uint64_t flags, uint64_t ratio, uint64_t pitch, uint64_t *handle)
{
    *handle = (uintptr_t)rubberband_new(rate, channels, flags, av_int2double(ratio), av_int2double(pitch));
    return true;
}
bool vrb_delete(uint64_t handle) { rubberband_delete(vrb_sdk(handle)); return true; }
bool vrb_bind(uint64_t host, uint64_t handle)
{
    RubberBandContext *s = vrb_ctx(host)->priv;
    s->rbs = vrb_sdk(handle);
    return true;
}
bool vrb_required(uint64_t handle, uint64_t *count)
{
    *count = rubberband_get_samples_required(vrb_sdk(handle));
    return true;
}
typedef struct ViveRubberBandCommand {
    AVFilterContext *ctx;
    const char *cmd, *args;
    char *result;
    int length, flags;
} ViveRubberBandCommand;
bool vrb_option(uint64_t command, uint64_t *status)
{
    ViveRubberBandCommand *c = (ViveRubberBandCommand *)(uintptr_t)command;
    *status = ff_filter_process_command(c->ctx, c->cmd, c->args, c->result, c->length, c->flags);
    return true;
}
bool vrb_scales(uint64_t host, uint64_t *tempo, uint64_t *pitch)
{
    RubberBandContext *s = vrb_ctx(host)->priv;
    *tempo = av_double2int(s->tempo);
    *pitch = av_double2int(s->pitch);
    return true;
}
bool vrb_ratio(uint64_t handle, uint64_t ratio)
{
    rubberband_set_time_ratio(vrb_sdk(handle), av_int2double(ratio));
    return true;
}
bool vrb_pitch(uint64_t handle, uint64_t pitch)
{
    rubberband_set_pitch_scale(vrb_sdk(handle), av_int2double(pitch));
    return true;
}

bool vrb_downstream(uint64_t h, uint64_t *code) { *code = ff_outlink_get_status(vrb_ctx(h)->outputs[0]); return true; }
bool vrb_upstream(uint64_t h, uint64_t code) { ff_inlink_set_status(vrb_ctx(h)->inputs[0], (int)code); return true; }
bool vrb_consume(uint64_t host, uint64_t count, uint64_t *code, uint64_t *raw)
{
    AVFrame *frame = NULL;
    *code = ff_inlink_consume_samples(vrb_ctx(host)->inputs[0], count, count, &frame);
    *raw = (uintptr_t)frame;
    return true;
}
bool vrb_ack(uint64_t host, uint64_t *changed, uint64_t *code)
{
    int status = 0;
    int64_t pts;
    *changed = ff_inlink_acknowledge_status(vrb_ctx(host)->inputs[0], &status, &pts);
    *code = status;
    return true;
}
bool vrb_frame_info(uint64_t frame, uint64_t *samples, uint64_t *pts)
{
    *samples = vrb_frame(frame)->nb_samples;
    *pts = vrb_frame(frame)->pts;
    return true;
}
bool vrb_process(uint64_t handle, uint64_t frame, uint64_t count, uint64_t eof)
{
    rubberband_process(vrb_sdk(handle), (const float *const *)vrb_frame(frame)->extended_data, count, eof);
    return true;
}
bool vrb_available(uint64_t h, uint64_t *count) { *count = rubberband_available(vrb_sdk(h)); return true; }
bool vrb_allocate(uint64_t host, uint64_t count, uint64_t *raw)
{
    AVFrame *frame = ff_get_audio_buffer(vrb_ctx(host)->outputs[0], count);
    *raw = (uintptr_t)frame;
    return frame != NULL;
}
bool vrb_frame_pts(uint64_t frame, uint64_t pts) { vrb_frame(frame)->pts = pts; return true; }
bool vrb_retrieve(uint64_t handle, uint64_t frame, uint64_t count, uint64_t *actual)
{
    *actual = rubberband_retrieve(vrb_sdk(handle), (float *const *)vrb_frame(frame)->extended_data, count);
    return true;
}
bool vrb_frame_count(uint64_t frame, uint64_t count) { vrb_frame(frame)->nb_samples = count; return true; }
bool vrb_free(uint64_t raw) { AVFrame *frame = vrb_frame(raw); av_frame_free(&frame); return true; }
bool vrb_send(uint64_t h, uint64_t frame, uint64_t *code) { *code = ff_filter_frame(vrb_ctx(h)->outputs[0], vrb_frame(frame)); return true; }
bool vrb_queued(uint64_t h, uint64_t *samples) { *samples = ff_inlink_queued_samples(vrb_ctx(h)->inputs[0]); return true; }
bool vrb_ready(uint64_t h) { ff_filter_set_ready(vrb_ctx(h), 100); return true; }
bool vrb_end(uint64_t h, uint64_t code, uint64_t pts) { ff_outlink_set_status(vrb_ctx(h)->outputs[0], (int)code, pts); return true; }
bool vrb_wanted(uint64_t h, uint64_t *yes) { *yes = ff_outlink_frame_wanted(vrb_ctx(h)->outputs[0]); return true; }
bool vrb_request(uint64_t h) { ff_inlink_request_frame(vrb_ctx(h)->inputs[0]); return true; }

static av_cold void uninit(AVFilterContext *ctx)
{
    RubberBandContext *s = ctx->priv;
    vive_rubberband_close((uintptr_t)s->rbs);
}
static int config_input(AVFilterLink *in)
{
    AVFilterContext *ctx = in->dst;
    RubberBandContext *s = ctx->priv;
    uint64_t options, status;
    if (!vive_rubberband_options(s->transients, s->detector, s->phase, s->window,
                                 s->smoothing, s->formant, s->opitch, s->channels,
                                 RubberBandOptionProcessRealTime, &options))
        return AVERROR_BUG;
    return vive_rubberband_config((uintptr_t)ctx, s->stream, sizeof(s->stream), (uintptr_t)s->rbs,
               in->sample_rate, in->ch_layout.nb_channels, options, av_double2int(s->tempo),
               av_double2int(s->pitch), AV_NOPTS_VALUE, AVERROR(ENOMEM), &status)
               ? (int)(int64_t)status : AVERROR_BUG;
}
static int activate(AVFilterContext *ctx)
{
    RubberBandContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    uint64_t status;
    return vive_rubberband_activate((uintptr_t)ctx, s->stream, sizeof(s->stream), (uintptr_t)s->rbs,
               out->sample_rate, out->time_base.num, out->time_base.den, AV_NOPTS_VALUE,
               AVERROR_EOF, AVERROR(ENOMEM), FFERROR_NOT_READY, &status)
               ? (int)(int64_t)status : AVERROR_BUG;
}
static int process_command(AVFilterContext *ctx, const char *cmd, const char *args,
                           char *res, int len, int flags)
{
    RubberBandContext *s = ctx->priv;
    ViveRubberBandCommand c = {ctx, cmd, args, res, len, flags};
    uint64_t status;
    return vive_rubberband_command((uintptr_t)ctx, (uintptr_t)&c, s->stream, sizeof(s->stream),
               (uintptr_t)s->rbs, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
#endif
