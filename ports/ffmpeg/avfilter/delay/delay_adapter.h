/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <delay.h>
#include "delay_options.h"

static AVFilterContext *vdl_ctx(uint64_t ctx) { return (AVFilterContext *)(uintptr_t)ctx; }
static AVFilterLink *vdl_input(uint64_t ctx)  { return vdl_ctx(ctx)->inputs[0]; }
static AVFilterLink *vdl_output(uint64_t ctx) { return vdl_ctx(ctx)->outputs[0]; }
static AudioDelayContext *vdl_priv(uint64_t ctx) { return vdl_ctx(ctx)->priv; }
static AVFrame *vdl_frame(uint64_t raw) { return (AVFrame *)(uintptr_t)raw; }

bool vdl_downstream(uint64_t ctx, uint64_t *code)
{
    *code = ff_outlink_get_status(vdl_output(ctx));
    return true;
}

bool vdl_stop_input(uint64_t ctx, uint64_t code)
{
    ff_inlink_set_status(vdl_input(ctx), (int)(int64_t)code);
    return true;
}

bool vdl_consume(uint64_t ctx, uint64_t *raw, uint64_t *why)
{
    AudioDelayContext *s = vdl_priv(ctx);
    int ret = ff_inlink_consume_frame(vdl_input(ctx), &s->input);
    if (ret < 0) {
        *why = ret;
        return false;
    }
    *raw = (uintptr_t)s->input;
    return true;
}

bool vdl_acknowledge(uint64_t ctx, uint64_t *code, uint64_t *pts)
{
    int status;
    int64_t clock;
    ff_inlink_acknowledge_status(vdl_input(ctx), &status, &clock);
    *code = status;
    *pts = clock;
    return true;
}

bool vdl_current_input(uint64_t ctx, uint64_t *disabled, uint64_t *tail)
{
    *disabled = vdl_ctx(ctx)->is_disabled;
    *tail = vdl_priv(ctx)->max_delay;
    return true;
}

bool vdl_at_eof(uint64_t ctx) { vdl_priv(ctx)->eof = 1; return true; }

bool vdl_set_eof(uint64_t ctx, uint64_t pts)
{
    ff_outlink_set_status(vdl_output(ctx), AVERROR_EOF, (int64_t)pts);
    return true;
}

bool vdl_wants_frame(uint64_t ctx) { return ff_outlink_frame_wanted(vdl_output(ctx)); }
bool vdl_request(uint64_t ctx) { ff_inlink_request_frame(vdl_input(ctx)); return true; }

bool vdl_rescale_pts(uint64_t ctx, uint64_t pts, uint64_t *next)
{
    *next = av_rescale_q((int64_t)pts, vdl_input(ctx)->time_base, vdl_output(ctx)->time_base);
    return true;
}

bool vdl_read_pts(uint64_t input, uint64_t *pts) { *pts = vdl_frame(input)->pts; return true; }
bool vdl_clock_set(uint64_t ctx, uint64_t next) { vdl_priv(ctx)->next_pts = (int64_t)next; return true; }

bool vdl_stamp(uint64_t ctx, uint64_t raw, uint64_t pts, uint64_t *duration)
{
    AVFilterLink *out = vdl_output(ctx);
    AVFrame *frame = vdl_frame(raw);
    frame->pts = (int64_t)pts;
    frame->duration = av_rescale_q(frame->nb_samples, (AVRational){1, out->sample_rate}, out->time_base);
    *duration = frame->duration;
    return true;
}

bool vdl_blank(uint64_t ctx, uint64_t samples, uint64_t *shell)
{
    *shell = (uintptr_t)ff_get_audio_buffer(vdl_output(ctx), (int)samples);
    return *shell != 0;
}

bool vdl_silence(uint64_t ctx, uint64_t shell)
{
    AVFrame *frame = vdl_frame(shell);
    av_samples_set_silence(frame->extended_data, 0, frame->nb_samples,
                           vdl_output(ctx)->ch_layout.nb_channels, frame->format);
    return true;
}

bool vdl_remaining(uint64_t ctx, uint64_t padding, uint64_t tail)
{
    AudioDelayContext *s = vdl_priv(ctx);
    s->padding = padding;
    s->max_delay = tail;
    return true;
}

bool vdl_copy_shell(uint64_t ctx, uint64_t raw, uint64_t *shell)
{
    AVFrame *in = vdl_frame(raw);
    if (!vdl_blank(ctx, in->nb_samples, shell))
        return false;
    av_frame_copy_props(vdl_frame(*shell), in);
    return true;
}

bool vdl_clear_pending(uint64_t ctx) { vdl_priv(ctx)->input = NULL; return true; }

bool vdl_row(uint64_t ctx, uint64_t input, uint64_t output, uint64_t channel)
{
    AudioDelayContext *s = vdl_priv(ctx);
    AVFrame *in = vdl_frame(input), *out = vdl_frame(output);
    ChanDelay *d = &s->chandelay[channel];
    uint64_t next, used;
    size_t width = s->block_align, size = (size_t)in->nb_samples * width;
    size_t ring_size = FFMAX(d->samples_size, (size_t)d->delay * width);
    if (!vive_adelay_row(in->extended_data[channel], size, out->extended_data[channel], size,
                         d->samples, ring_size, width, in->format == AV_SAMPLE_FMT_U8P ? 0x80 : 0,
                         d->delay, d->index, d->delay_index, &next, &used))
        return false;
    d->index = next;
    d->delay_index = used;
    return true;
}

bool vdl_release_shell(uint64_t shell)
{
    AVFrame *frame = vdl_frame(shell);
    av_frame_free(&frame);
    return true;
}

bool vdl_send_shell(uint64_t ctx, uint64_t shell, uint64_t *status)
{
    *status = ff_filter_frame(vdl_output(ctx), vdl_frame(shell));
    return true;
}

static int activate(AVFilterContext *ctx)
{
    AudioDelayContext *s = ctx->priv;
    uint64_t status;
    if (!vive_adelay_activate((uintptr_t)ctx, (uintptr_t)s->input, !!s->delays,
                              s->nb_delays, s->padding, s->offset, s->next_pts,
                              s->eof, AV_NOPTS_VALUE, AVERROR_EOF, AVERROR(ENOMEM), FFERROR_NOT_READY, &status))
        return AVERROR_BUG;
    return (int)(int64_t)status;
}

bool vdl_release_history(uint64_t ctx, uint64_t channel)
{
    av_freep(&vdl_priv(ctx)->chandelay[channel].samples);
    return true;
}

bool vdl_release_channels(uint64_t ctx)
{
    av_freep(&vdl_priv(ctx)->chandelay);
    return true;
}

static av_cold void uninit(AVFilterContext *ctx)
{
    AudioDelayContext *s = ctx->priv;
    vive_adelay_uninit((uintptr_t)ctx, s->chandelay ? s->nb_delays : 0);
}
