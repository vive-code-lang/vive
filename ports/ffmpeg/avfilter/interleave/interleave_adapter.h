/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_interleave.h"

bool ff_vive_inter_name(uint64_t i, uint64_t *name)
{
    *name = (uintptr_t)av_asprintf("input%u", (unsigned)i);
    return *name != 0;
}

bool ff_vive_inter_add_video(uint64_t raw, uint64_t name, uint64_t *ret)
{
    AVFilterPad pad = { .name = (const char *)(uintptr_t)name, .type = AVMEDIA_TYPE_VIDEO,
                        .get_buffer.video = ff_null_get_video_buffer };
    *ret = (int64_t)ff_append_inpad_free_name((void *)(uintptr_t)raw, &pad);
    return true;
}

bool ff_vive_inter_add_audio(uint64_t raw, uint64_t name, uint64_t *ret)
{
    AVFilterPad pad = { .name = (const char *)(uintptr_t)name, .type = AVMEDIA_TYPE_AUDIO,
                        .get_buffer.audio = ff_null_get_audio_buffer };
    *ret = (int64_t)ff_append_inpad_free_name((void *)(uintptr_t)raw, &pad);
    return true;
}

static av_cold int init(AVFilterContext *ctx)
{
    const InterleaveContext *s = ctx->priv;
    uint64_t ret;
    return vive_interleave_init((uintptr_t)ctx, s->nb_inputs, ctx->filter->outputs[0].type,
                                AVMEDIA_TYPE_VIDEO, (int64_t)AVERROR(ENOMEM), &ret) ? (int)ret : AVERROR_BUG;
}

bool ff_vive_inter_clock(uint64_t raw, uint64_t num, uint64_t den)
{
    ((AVFilterLink *)(uintptr_t)raw)->time_base = (AVRational){num, den};
    return true;
}

bool ff_vive_inter_master(uint64_t raw, uint64_t i, uint64_t frame_num, uint64_t frame_den)
{
    AVFilterLink *out = (void *)(uintptr_t)raw, *in = out->src->inputs[i];
    out->w = in->w; out->h = in->h; out->sample_aspect_ratio = in->sample_aspect_ratio;
    out->format = in->format;
    ff_filter_link(out)->frame_rate = (AVRational){frame_num, frame_den};
    return true;
}

bool ff_vive_inter_geometry(uint64_t raw, uint64_t i, uint64_t *w, uint64_t *h, uint64_t *num, uint64_t *den)
{
    AVFilterLink *in = ((AVFilterLink *)(uintptr_t)raw)->src->inputs[i];
    *w = in->w; *h = in->h; *num = (int64_t)in->sample_aspect_ratio.num; *den = (int64_t)in->sample_aspect_ratio.den;
    return true;
}

bool ff_vive_inter_mismatch(uint64_t raw, uint64_t i)
{
    AVFilterLink *out = (void *)(uintptr_t)raw, *in = out->src->inputs[i];
    av_log(out->src, AV_LOG_ERROR, "Parameters for input link %s (size %dx%d, SAR %d:%d) do not match the corresponding output link parameters (%dx%d, SAR %d:%d)\n",
           out->src->input_pads[i].name, in->w, in->h, in->sample_aspect_ratio.num, in->sample_aspect_ratio.den,
           out->w, out->h, out->sample_aspect_ratio.num, out->sample_aspect_ratio.den);
    return true;
}

static int config_output(AVFilterLink *out)
{
    uint64_t ret;
    return vive_interleave_config((uintptr_t)out, out->src->nb_inputs, out->type, AVMEDIA_TYPE_VIDEO, AV_TIME_BASE,
                                  (int64_t)AVERROR(EINVAL), &ret) ? (int)ret : AVERROR_BUG;
}

bool ff_vive_inter_status(uint64_t raw, uint64_t *status)
{
    *status = (int64_t)ff_outlink_get_status(((AVFilterContext *)(uintptr_t)raw)->outputs[0]);
    return true;
}

bool ff_vive_inter_set_input(uint64_t raw, uint64_t i, uint64_t code)
{
    ff_inlink_set_status(((AVFilterContext *)(uintptr_t)raw)->inputs[i], (int)code);
    return true;
}

bool ff_vive_inter_ack(uint64_t raw, uint64_t i, uint64_t *ret)
{
    int status; int64_t pts;
    *ret = (int64_t)ff_inlink_acknowledge_status(((AVFilterContext *)(uintptr_t)raw)->inputs[i], &status, &pts);
    return true;
}

bool ff_vive_inter_finish(uint64_t raw, uint64_t code)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    const InterleaveContext *s = ctx->priv;
    ff_outlink_set_status(ctx->outputs[0], (int)code, s->pts);
    return true;
}

bool ff_vive_inter_queued(uint64_t raw, uint64_t i, uint64_t *count)
{
    *count = ff_inlink_queued_frames(((AVFilterContext *)(uintptr_t)raw)->inputs[i]);
    return true;
}

bool ff_vive_inter_peek(uint64_t raw, uint64_t i, uint64_t *pts)
{
    *pts = ff_inlink_peek_frame(((AVFilterContext *)(uintptr_t)raw)->inputs[i], 0)->pts;
    return true;
}

bool ff_vive_inter_rescale(uint64_t raw, uint64_t i, uint64_t pts, uint64_t num, uint64_t den, uint64_t *normalized)
{
    AVFilterLink *in = ((AVFilterContext *)(uintptr_t)raw)->inputs[i];
    *normalized = av_rescale_q((int64_t)pts, in->time_base, (AVRational){num, den});
    return true;
}

bool ff_vive_inter_warning(uint64_t raw)
{
    av_log((void *)(uintptr_t)raw, AV_LOG_WARNING, "NOPTS value for input frame cannot be accepted, frame discarded\n");
    return true;
}

bool ff_vive_inter_take(uint64_t raw, uint64_t i, uint64_t *owner, uint64_t *result)
{
    AVFrame *frame;
    *result = (int64_t)ff_inlink_consume_frame(((AVFilterContext *)(uintptr_t)raw)->inputs[i], &frame);
    *owner = (uintptr_t)frame;
    return true;
}

bool ff_vive_inter_duration(uint64_t owner, uint64_t *duration)
{
    *duration = ((AVFrame *)(uintptr_t)owner)->duration;
    return true;
}

bool ff_vive_inter_send(uint64_t raw, uint64_t owner, uint64_t pts, uint64_t duration, uint64_t num, uint64_t den, uint64_t *ret)
{
    AVFilterContext *ctx = (void *)(uintptr_t)raw;
    AVFrame *frame = (void *)(uintptr_t)owner;
    InterleaveContext *s = ctx->priv;
    frame->pts = s->pts = (int64_t)pts;
    frame->duration = (int64_t)duration;
    frame->time_base = (AVRational){num, den};
    *ret = (int64_t)ff_filter_frame(ctx->outputs[0], frame);
    return true;
}

bool ff_vive_inter_release(uint64_t owner)
{
    AVFrame *frame = (void *)(uintptr_t)owner;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_inter_wanted(uint64_t raw, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(((AVFilterContext *)(uintptr_t)raw)->outputs[0]);
    return true;
}

bool ff_vive_inter_input_status(uint64_t raw, uint64_t i, uint64_t *status)
{
    *status = (int64_t)ff_outlink_get_status(((AVFilterContext *)(uintptr_t)raw)->inputs[i]);
    return true;
}

bool ff_vive_inter_request(uint64_t raw, uint64_t i)
{
    ff_inlink_request_frame(((AVFilterContext *)(uintptr_t)raw)->inputs[i]);
    return true;
}

bool ff_vive_inter_ready(uint64_t raw, uint64_t priority)
{
    ff_filter_set_ready((void *)(uintptr_t)raw, priority);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    const InterleaveContext *s = ctx->priv;
    uint64_t ret;
    return vive_interleave_activate((uintptr_t)ctx, ctx->nb_inputs, s->duration_mode, AV_TIME_BASE, (int64_t)AVERROR_EOF,
                                    (int64_t)AVERROR_INVALIDDATA, (int64_t)FFERROR_NOT_READY, &ret) ? (int)ret : AVERROR_BUG;
}
