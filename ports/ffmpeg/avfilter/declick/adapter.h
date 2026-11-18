/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "declick_config.h"
#include "declick_channel.h"

bool vdeclick_output_status(uint64_t ctx, uint64_t *status)
{
    *status = (int64_t)ff_outlink_get_status(dc_ctx(ctx)->outputs[0]);
    return true;
}
bool vdeclick_stop_input(uint64_t ctx, uint64_t status)
{
    ff_inlink_set_status(dc_ctx(ctx)->inputs[0], (int64_t)status);
    return true;
}
bool vdeclick_consume(uint64_t ctx, uint64_t count, uint64_t *raw, uint64_t *samples,
                      uint64_t *pts, uint64_t *active, uint64_t *code)
{
    AVFrame *frame = NULL;
    int ret = ff_inlink_consume_samples(dc_ctx(ctx)->inputs[0], count, count, &frame);
    *code = (int64_t)ret;
    *raw = (uintptr_t)frame;
    *samples = frame ? frame->nb_samples : 0;
    *pts = frame ? frame->pts : AV_NOPTS_VALUE;
    *active = !dc_ctx(ctx)->is_disabled;
    return true;
}
bool vdeclick_write_input(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t *status)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    *status = (int64_t)av_audio_fifo_write(s->fifo, (void **)dc_frame(raw)->extended_data, samples);
    return true;
}
bool vdeclick_write_enabled(uint64_t ctx, uint64_t samples, uint64_t enabled)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    if (!vive_dc_enabled(DC_PLANE(s->enabled,0,samples), samples, enabled, HAVE_BIGENDIAN))
        return false;
    av_audio_fifo_write(s->efifo, (void **)s->enabled->extended_data, samples);
    return true;
}
bool vdeclick_free(uint64_t raw)
{
    AVFrame *f = dc_frame(raw);
    av_frame_free(&f);
    return true;
}
bool vdeclick_queued(uint64_t ctx, uint64_t *count)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    *count = av_audio_fifo_size(s->fifo);
    return true;
}
bool vdeclick_new_frame(uint64_t ctx, uint64_t count, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(dc_ctx(ctx)->outputs[0], count);
    return true;
}
bool vdeclick_peek(uint64_t ctx, uint64_t length, uint64_t enabled, uint64_t *status)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    AVFrame *frame = enabled ? s->enabled : s->in;
    *status = (int64_t)av_audio_fifo_peek(enabled ? s->efifo : s->fifo,
                                         (void **)frame->extended_data, length);
    return true;
}
bool vdeclick_dispatch(uint64_t ctx, uint64_t output, uint64_t phase, uint64_t *code)
{
    AVFilterContext *c = dc_ctx(ctx);
    DcSlice slice = { dc_frame(output), phase };
    *code = (int64_t)ff_filter_execute(c, filter_channel, &slice, NULL, c->inputs[0]->ch_layout.nb_channels);
    return true;
}
bool vdeclick_pending(uint64_t ctx, uint64_t ch, uint64_t *count)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    *count = s->chan[ch].pending;
    return true;
}
bool vdeclick_repaired(uint64_t ctx, uint64_t ch, uint64_t hop, uint64_t *count)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    return vive_dc_repairs(DC_PLANE(s->is,ch,hop), hop, HAVE_BIGENDIAN, count);
}
bool vdeclick_drain(uint64_t ctx, uint64_t enabled, uint64_t n)
{
    AudioDeclickContext *s = dc_ctx(ctx)->priv;
    av_audio_fifo_drain(enabled ? s->efifo : s->fifo, n);
    return true;
}
bool vdeclick_submit(uint64_t ctx, uint64_t raw, uint64_t samples, uint64_t pts, uint64_t *status)
{
    AVFrame *frame = dc_frame(raw);
    frame->nb_samples = samples;
    frame->pts = pts;
    *status = (int64_t)ff_filter_frame(dc_ctx(ctx)->outputs[0], frame);
    return true;
}
bool vdeclick_ack(uint64_t ctx, uint64_t *yes, uint64_t *code)
{
    int status = 0;
    int64_t timestamp;
    *yes = ff_inlink_acknowledge_status(dc_ctx(ctx)->inputs[0], &status, &timestamp);
    *code = (int64_t)status;
    return true;
}
bool vdeclick_end_output(uint64_t ctx, uint64_t code, uint64_t pts)
{
    ff_outlink_set_status(dc_ctx(ctx)->outputs[0], (int64_t)code, (int64_t)pts);
    return true;
}
bool vdeclick_ready(uint64_t ctx) { ff_filter_set_ready(dc_ctx(ctx), 100); return true; }
bool vdeclick_wanted(uint64_t ctx, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(dc_ctx(ctx)->outputs[0]); return true;
}
bool vdeclick_request(uint64_t ctx) { ff_inlink_request_frame(dc_ctx(ctx)->inputs[0]); return true; }

static int activate(AVFilterContext *ctx)
{
    AudioDeclickContext *s = ctx->priv;
    AVFilterLink *out = ctx->outputs[0];
    uint64_t status;
    if (!vive_dc_activate((uintptr_t)ctx, s->progress, sizeof(s->progress), s->window_size,
                          s->hop_size, s->overlap_skip, s->nb_channels, out->sample_rate,
                          out->time_base.num, out->time_base.den, (int64_t)AVERROR_EOF,
                          (int64_t)FFERROR_NOT_READY, (int64_t)AVERROR(ENOMEM), &status))
        return AVERROR_BUG;
    return (int64_t)status;
}
