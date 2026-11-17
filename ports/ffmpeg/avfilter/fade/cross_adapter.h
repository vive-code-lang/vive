/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "cross_host.h"

bool xf_add_pad(uint64_t ctx, uint64_t index, uint64_t *status)
{
    AVFilterPad pad = { .name = av_asprintf("crossfade%d", (int)index), .type = AVMEDIA_TYPE_AUDIO };
    *status = pad.name ? ff_append_inpad_free_name(fade_context(ctx), &pad) : AVERROR(ENOMEM);
    return true;
}

bool xf_output_status(uint64_t ctx, uint64_t *status)
{
    *status = ff_outlink_get_status(fade_context(ctx)->outputs[0]);
    return true;
}

bool xf_stop_input(uint64_t ctx, uint64_t index, uint64_t status)
{
    ff_inlink_set_status(fade_context(ctx)->inputs[index], (int)status);
    return true;
}

bool xf_frames(uint64_t ctx, uint64_t index, uint64_t *count)
{
    *count = ff_inlink_queued_frames(fade_context(ctx)->inputs[index]);
    return true;
}

bool xf_queued(uint64_t ctx, uint64_t index, uint64_t *count)
{
    *count = ff_inlink_queued_samples(fade_context(ctx)->inputs[index]);
    return true;
}

bool xf_head_size(uint64_t ctx, uint64_t index, uint64_t *count)
{
    *count = ff_inlink_peek_frame(fade_context(ctx)->inputs[index], 0)->nb_samples;
    return true;
}

bool xf_eof(uint64_t ctx, uint64_t index, uint64_t *closed)
{
    *closed = ff_outlink_get_status(fade_context(ctx)->inputs[index]) != 0;
    return true;
}

bool xf_acknowledge(uint64_t ctx, uint64_t index, uint64_t *status, uint64_t *pts)
{
    int code;
    int64_t timestamp;
    if (!ff_inlink_acknowledge_status(fade_context(ctx)->inputs[index], &code, &timestamp))
        return false;
    *status = code;
    *pts = timestamp;
    return true;
}

bool xf_end_output(uint64_t ctx, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(fade_context(ctx)->outputs[0], (int)status, (int64_t)pts);
    return true;
}

bool xf_wanted(uint64_t ctx) { return ff_outlink_frame_wanted(fade_context(ctx)->outputs[0]); }

bool xf_request(uint64_t ctx, uint64_t index)
{
    ff_inlink_request_frame(fade_context(ctx)->inputs[index]);
    return true;
}

bool xf_advance(uint64_t ctx, uint64_t next)
{
    ((AudioFadeContext *)fade_context(ctx)->priv)->xfade_idx = next;
    ff_filter_set_ready(fade_context(ctx), 10);
    return true;
}

bool xf_short(uint64_t ctx, uint64_t kind, uint64_t index, uint64_t reported, uint64_t range, uint64_t missing)
{
    static const char *const names[] = { "crossfade", "fade-out", "fade-in" };
    av_log(fade_context(ctx), AV_LOG_WARNING, "Input %d duration (%d samples) is shorter than "
           "crossfade duration (%"PRId64" samples), %s will be shorter by %"PRId64" samples.\n",
           (int)index, (int)reported, (int64_t)range, names[kind], (int64_t)missing);
    return true;
}

bool xf_allocate(uint64_t ctx, uint64_t count, uint64_t *raw, uint64_t *why)
{
    AVFrame *frame = ff_get_audio_buffer(fade_context(ctx)->outputs[0], (int)count);
    if (!frame) {
        *why = AVERROR(ENOMEM);
        return false;
    }
    *raw = (uintptr_t)frame;
    return true;
}

/* UINT64_MAX requests a whole frame. Explicit sample counts can be zero
 * when a duration shorter than half a sample rounds down. */
bool xf_dequeue(uint64_t ctx, uint64_t index, uint64_t count, uint64_t *raw, uint64_t *why)
{
    AVFilterLink *input = fade_context(ctx)->inputs[index];
    AVFrame *frame;
    int ret = count == UINT64_MAX ? ff_inlink_consume_frame(input, &frame)
                                  : ff_inlink_consume_samples(input, (int)count, (int)count, &frame);
    if (ret < 0) {
        *why = ret;
        return false;
    }
    *raw = (uintptr_t)frame;
    return true;
}

bool xf_clock_fields(uint64_t ctx, uint64_t raw, uint64_t *pts, uint64_t *samples,
                     uint64_t *rate, uint64_t *num, uint64_t *den)
{
    AVFilterLink *out = fade_context(ctx)->outputs[0];
    *pts = ((AudioFadeContext *)fade_context(ctx)->priv)->pts;
    *samples = fade_frame(raw)->nb_samples;
    *rate = out->sample_rate;
    *num = out->time_base.num;
    *den = out->time_base.den;
    return true;
}

bool xf_stamp(uint64_t ctx, uint64_t raw, uint64_t pts, uint64_t next)
{
    fade_frame(raw)->pts = (int64_t)pts;
    ((AudioFadeContext *)fade_context(ctx)->priv)->pts = (int64_t)next;
    return true;
}

bool xf_render(uint64_t output, uint64_t first, uint64_t second, uint64_t mode,
               uint64_t start, uint64_t direction, uint64_t count, uint64_t curve, uint64_t curve2)
{
    return fade_render(fade_frame(output), fade_frame(first), fade_frame(second),
                       (int)mode, (int64_t)start, (int64_t)direction, (int64_t)count,
                       (int)curve, (int)curve2, 0.0, 1.0);
}

static int activate(AVFilterContext *ctx)
{
    AudioFadeContext *s = ctx->priv;
    uint64_t status;
    return vive_fade_cross_activate((uintptr_t)ctx, s->xfade_idx, s->nb_inputs, s->nb_samples,
                                   s->overlap, s->curve, s->curve2, FFERROR_NOT_READY, &status)
           ? (int)(int64_t)status : AVERROR_BUG;
}

static av_cold int acrossfade_init(AVFilterContext *ctx)
{
    AudioFadeContext *s = ctx->priv;
    uint64_t status;
    return vive_fade_cross_init((uintptr_t)ctx, s->nb_inputs, &status) ? (int)(int64_t)status : AVERROR_BUG;
}
