/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg's public expression/rational services and concrete link/frame storage. */
#ifndef VIVE_AVFILTER_SETTB_ADAPTER_H
#define VIVE_AVFILTER_SETTB_ADAPTER_H
#include "vive_settb.h"
#include "libavutil/intfloat.h"

static AVFilterContext *settb_context(uint64_t raw)
{
    return (AVFilterContext *)(uintptr_t)raw;
}

bool ff_vive_settb_geometry(uint64_t raw)
{
    AVFilterContext *ctx = settb_context(raw);
    ctx->outputs[0]->w = ctx->inputs[0]->w;
    ctx->outputs[0]->h = ctx->inputs[0]->h;
    return true;
}

bool ff_vive_settb_variable(uint64_t raw, uint64_t index, uint64_t num, uint64_t den)
{
    SetTBContext *s = settb_context(raw)->priv;
    s->var_values[index] = av_q2d((AVRational){(int)num, (int)den});
    return true;
}

bool ff_vive_settb_evaluate(uint64_t raw, uint64_t *bits, uint64_t *code)
{
    SetTBContext *s = settb_context(raw)->priv;
    double value = 0;
    *code = av_expr_parse_and_eval(&value, s->tb_expr, var_names, s->var_values,
                                  NULL, NULL, NULL, NULL, NULL, 0, NULL);
    *bits = av_double2int(value);
    return true;
}

bool ff_vive_settb_rational(uint64_t bits, uint64_t limit, uint64_t *num, uint64_t *den)
{
    AVRational q = av_d2q(av_int2double(bits), (int)limit);
    *num = q.num;
    *den = q.den;
    return true;
}

bool ff_vive_settb_configured(uint64_t raw, uint64_t num, uint64_t den)
{
    AVFilterContext *ctx = settb_context(raw);
    AVRational src = ctx->inputs[0]->time_base, dst = {(int)num, (int)den};
    ctx->outputs[0]->time_base = dst;
    av_log(ctx, AV_LOG_VERBOSE, "tb:%d/%d -> tb:%d/%d\n", src.num, src.den, dst.num, dst.den);
    return true;
}

bool ff_vive_settb_expression_error(uint64_t raw)
{
    AVFilterContext *ctx = settb_context(raw);
    SetTBContext *s = ctx->priv;
    av_log(ctx, AV_LOG_ERROR, "Invalid expression '%s' for timebase.\n", s->tb_expr);
    return true;
}

bool ff_vive_settb_ratio_error(uint64_t raw, uint64_t num, uint64_t den)
{
    av_log(settb_context(raw), AV_LOG_ERROR, "Invalid non-positive values for the timebase num:%d or den:%d.\n",
           (int)num, (int)den);
    return true;
}

static int config_output_props(AVFilterLink *out)
{
    AVFilterContext *ctx = out->src;
    AVFilterLink *in = ctx->inputs[0];
    uint64_t result;
    return vive_settb_config((uintptr_t)ctx, in->time_base.num, in->time_base.den, in->sample_rate,
                             AVERROR(EINVAL), &result) ? (int)result : AVERROR_BUG;
}

bool ff_vive_settb_backwards(uint64_t raw, uint64_t *status)
{
    *status = ff_outlink_get_status(settb_context(raw)->outputs[0]);
    return true;
}

bool ff_vive_settb_stop(uint64_t raw, uint64_t status)
{
    ff_inlink_set_status(settb_context(raw)->inputs[0], (int)status);
    return true;
}

bool ff_vive_settb_take(uint64_t raw, uint64_t *frame, uint64_t *code)
{
    AVFrame *in = NULL;
    *code = ff_inlink_consume_frame(settb_context(raw)->inputs[0], &in);
    *frame = (uintptr_t)in;
    return true;
}

bool ff_vive_settb_fields(uint64_t raw, uint64_t *pts, uint64_t *duration)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    *pts = frame->pts;
    *duration = frame->duration;
    return true;
}

bool ff_vive_settb_trace(uint64_t raw, uint64_t before, uint64_t after)
{
    AVFilterContext *ctx = settb_context(raw);
    AVRational src = ctx->inputs[0]->time_base, dst = ctx->outputs[0]->time_base;
    av_log(ctx, AV_LOG_DEBUG, "tb:%d/%d pts:%"PRId64" -> tb:%d/%d pts:%"PRId64"\n",
           src.num, src.den, (int64_t)before, dst.num, dst.den, (int64_t)after);
    return true;
}

bool ff_vive_settb_stamp(uint64_t raw, uint64_t pts, uint64_t duration)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    frame->pts = (int64_t)pts;
    frame->duration = (int64_t)duration;
    return true;
}

bool ff_vive_settb_send(uint64_t raw, uint64_t frame, uint64_t *code)
{
    *code = ff_filter_frame(settb_context(raw)->outputs[0], (AVFrame *)(uintptr_t)frame);
    return true;
}

bool ff_vive_settb_release(uint64_t raw)
{
    AVFrame *frame = (AVFrame *)(uintptr_t)raw;
    av_frame_free(&frame);
    return true;
}

bool ff_vive_settb_ack(uint64_t raw, uint64_t *status, uint64_t *pts, uint64_t *done)
{
    int s = 0;
    int64_t t = AV_NOPTS_VALUE;
    *done = ff_inlink_acknowledge_status(settb_context(raw)->inputs[0], &s, &t);
    *status = s;
    *pts = t;
    return true;
}

bool ff_vive_settb_eof(uint64_t raw, uint64_t status, uint64_t pts)
{
    ff_outlink_set_status(settb_context(raw)->outputs[0], (int)status, (int64_t)pts);
    return true;
}

bool ff_vive_settb_wanted(uint64_t raw, uint64_t *yes)
{
    *yes = ff_outlink_frame_wanted(settb_context(raw)->outputs[0]);
    return true;
}

bool ff_vive_settb_request(uint64_t raw)
{
    ff_inlink_request_frame(settb_context(raw)->inputs[0]);
    return true;
}

static int activate(AVFilterContext *ctx)
{
    AVRational in = ctx->inputs[0]->time_base, out = ctx->outputs[0]->time_base;
    uint64_t result;
    return vive_settb_activate((uintptr_t)ctx, in.num, in.den, out.num, out.den, FFERROR_NOT_READY, AVERROR_BUG, &result)
           ? (int)result : AVERROR_BUG;
}
#endif
