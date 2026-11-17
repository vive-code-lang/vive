/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "audio_frames.h"

int ff_vive_audio_result(bool accepted, const uint64_t *status)
{
    return accepted ? (int)*status : AVERROR_BUG;
}

static AVFilterContext *vaf_context(uint64_t ctx)
{
    return (AVFilterContext *)(uintptr_t)ctx;
}
static AVFrame *vaf_frame(uint64_t raw)
{
    return (AVFrame *)(uintptr_t)raw;
}

bool vaf_out_status(uint64_t ctx, uint64_t *status)
{
    *status = ff_outlink_get_status(vaf_context(ctx)->outputs[0]);
    return true;
}
bool vaf_stop_input(uint64_t ctx, uint64_t status)
{
    ff_inlink_set_status(vaf_context(ctx)->inputs[0], (int)status);
    return true;
}
bool vaf_ack(uint64_t ctx, uint64_t *changed, uint64_t *status, uint64_t *pts)
{
    int code = 0;
    int64_t time = AV_NOPTS_VALUE;
    *changed = ff_inlink_acknowledge_status(vaf_context(ctx)->inputs[0], &code, &time);
    *status = code;
    *pts = time;
    return true;
}
bool vaf_set_status(uint64_t ctx, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(vaf_context(ctx)->outputs[0], (int)status, (int64_t)pts);
    return true;
}
bool vaf_wanted(uint64_t ctx, uint64_t *wanted)
{
    *wanted = ff_outlink_frame_wanted(vaf_context(ctx)->outputs[0]);
    return true;
}
bool vaf_request(uint64_t ctx)
{
    ff_inlink_request_frame(vaf_context(ctx)->inputs[0]);
    return true;
}
bool vaf_take(uint64_t ctx, uint64_t *raw, uint64_t *ret)
{
    AVFrame *frame = NULL;
    *ret = ff_inlink_consume_frame(vaf_context(ctx)->inputs[0], &frame);
    *raw = (uintptr_t)frame;
    return true;
}
bool vaf_take_samples(uint64_t ctx, uint64_t goal, uint64_t *raw, uint64_t *ret)
{
    AVFrame *frame = NULL;
    *ret = ff_inlink_consume_samples(vaf_context(ctx)->inputs[0], goal, goal, &frame);
    *raw = (uintptr_t)frame;
    return true;
}
bool vaf_buffer(uint64_t ctx, uint64_t count, uint64_t *raw)
{
    *raw = (uintptr_t)ff_get_audio_buffer(vaf_context(ctx)->outputs[0], count);
    return true;
}
bool vaf_samples(uint64_t raw, uint64_t *count, uint64_t *pts)
{
    AVFrame *frame = vaf_frame(raw);
    *count = frame->nb_samples;
    *pts = frame->pts;
    return true;
}
bool vaf_silence(uint64_t raw, uint64_t start, uint64_t count)
{
    AVFrame *frame = vaf_frame(raw);
    av_samples_set_silence(frame->extended_data, start, count, frame->ch_layout.nb_channels, frame->format);
    return true;
}
bool vaf_send(uint64_t ctx, uint64_t raw, uint64_t *ret)
{
    *ret = ff_filter_frame(vaf_context(ctx)->outputs[0], vaf_frame(raw));
    return true;
}
bool vaf_free(uint64_t raw)
{
    AVFrame *frame = vaf_frame(raw);
    av_frame_free(&frame);
    return true;
}
bool vaf_queued_samples(uint64_t ctx, uint64_t *count)
{
    *count = ff_inlink_queued_samples(vaf_context(ctx)->inputs[0]);
    return true;
}
bool vaf_queued_frames(uint64_t ctx, uint64_t *count)
{
    *count = ff_inlink_queued_frames(vaf_context(ctx)->inputs[0]);
    return true;
}
bool vaf_ready(uint64_t ctx)
{
    ff_filter_set_ready(vaf_context(ctx), 100);
    return true;
}
bool vaf_copy_props(uint64_t out, uint64_t in, uint64_t *ret)
{
    *ret = av_frame_copy_props(vaf_frame(out), vaf_frame(in));
    return true;
}
bool vaf_copy_data(uint64_t out, uint64_t in, uint64_t *ret)
{
    *ret = av_frame_copy(vaf_frame(out), vaf_frame(in));
    return true;
}
bool vaf_copy_prefix(uint64_t out, uint64_t in, uint64_t count)
{
    AVFrame *src = vaf_frame(in), *dst = vaf_frame(out);
    av_samples_copy(dst->extended_data, src->extended_data, 0, 0, count, src->ch_layout.nb_channels, src->format);
    return true;
}
bool vaf_clock(uint64_t ctx, uint64_t output, uint64_t *rate, uint64_t *num, uint64_t *den)
{
    AVFilterContext *filter = vaf_context(ctx);
    AVFilterLink *link = output ? filter->outputs[0] : filter->inputs[0];
    *rate = link->sample_rate;
    *num = link->time_base.num;
    *den = link->time_base.den;
    return true;
}
bool vaf_pts(uint64_t raw, uint64_t pts)
{
    vaf_frame(raw)->pts = (int64_t)pts;
    return true;
}
