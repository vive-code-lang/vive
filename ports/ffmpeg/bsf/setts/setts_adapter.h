/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_bsf_setts.h>
#include "libavutil/intfloat.h"

typedef struct SetTSExpression {
    const char *name;
    const char *text;
    AVExpr **target;
} SetTSExpression;

typedef struct SetTSParser {
    AVBSFContext *ctx;
    SetTSExpression entries[4];
} SetTSParser;

bool ff_vive_setts_allocate(uint64_t context, uint64_t *complete)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    SetTSContext *s = ctx->priv_data;
    s->prev_inpkt = av_packet_alloc();
    s->prev_outpkt = av_packet_alloc();
    s->cur_pkt = av_packet_alloc();
    *complete = s->prev_inpkt && s->prev_outpkt && s->cur_pkt;
    return true;
}

bool ff_vive_setts_parse(uint64_t parser, uint64_t index, uint64_t *status)
{
    SetTSParser *job = (SetTSParser *)(uintptr_t)parser;
    SetTSExpression *expr = &job->entries[index];
    int ret = av_expr_parse(expr->target, expr->text, var_names, NULL, NULL,
                            NULL, NULL, 0, job->ctx);
    if (ret < 0)
        av_log(job->ctx, AV_LOG_ERROR, "Error while parsing %s expression '%s'\n",
               expr->name, expr->text);
    *status = ret;
    return true;
}

bool ff_vive_setts_receive(uint64_t ctx, uint64_t out, uint64_t *status)
{
    *status = ff_bsf_get_packet_ref((AVBSFContext *)(uintptr_t)ctx, (AVPacket *)(uintptr_t)out);
    return true;
}

bool ff_vive_setts_occupied(uint64_t packet, uint64_t *live)
{
    *live = ((const AVPacket *)(uintptr_t)packet)->data != NULL;
    return true;
}

bool ff_vive_setts_timestamps(uint64_t handle, uint64_t *pts, uint64_t *dts, uint64_t *duration)
{
    const AVPacket *p = (const AVPacket *)(uintptr_t)handle;
    *pts = p->pts;
    *dts = p->dts;
    *duration = p->duration;
    return true;
}

bool ff_vive_setts_position(uint64_t handle, uint64_t *pos)
{
    *pos = ((const AVPacket *)(uintptr_t)handle)->pos;
    return true;
}

bool ff_vive_setts_expressions(uint64_t context, uint64_t *common, uint64_t *duration,
                               uint64_t *pts, uint64_t *dts, uint64_t *has_pts, uint64_t *has_dts)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    SetTSContext *s = ctx->priv_data;
    *common = (uintptr_t)s->ts_expr;
    *duration = (uintptr_t)s->duration_expr;
    *pts = (uintptr_t)s->pts_expr;
    *dts = (uintptr_t)s->dts_expr;
    *has_pts = s->pts_str != NULL;
    *has_dts = s->dts_str != NULL;
    return true;
}

bool ff_vive_setts_evaluate(uint64_t context, uint64_t expression, uint64_t *value)
{
    AVBSFContext *ctx = (AVBSFContext *)(uintptr_t)context;
    SetTSContext *s = ctx->priv_data;
    *value = av_double2int(av_expr_eval((AVExpr *)(uintptr_t)expression, s->var_values, NULL));
    return true;
}

bool ff_vive_setts_llrint(uint64_t bits, uint64_t *value)
{
    *value = llrint(av_int2double(bits));
    return true;
}

bool ff_vive_setts_move(uint64_t dst, uint64_t src)
{
    av_packet_move_ref((AVPacket *)(uintptr_t)dst, (AVPacket *)(uintptr_t)src);
    return true;
}

bool ff_vive_setts_unref(uint64_t packet)
{
    av_packet_unref((AVPacket *)(uintptr_t)packet);
    return true;
}

bool ff_vive_setts_reference(uint64_t dst, uint64_t src, uint64_t *status)
{
    *status = av_packet_ref((AVPacket *)(uintptr_t)dst, (const AVPacket *)(uintptr_t)src);
    return true;
}

bool ff_vive_setts_stamp(uint64_t packet, uint64_t pts, uint64_t dts, uint64_t duration)
{
    AVPacket *p = (AVPacket *)(uintptr_t)packet;
    p->pts = pts;
    p->dts = dts;
    p->duration = duration;
    return true;
}

static int setts_init(AVBSFContext *ctx)
{
    SetTSContext *s = ctx->priv_data;
    SetTSParser parser = { ctx, {
        { "ts", s->ts_str, &s->ts_expr },
        { "duration", s->duration_str, &s->duration_expr },
        { "pts", s->pts_str, &s->pts_expr },
        { "dts", s->dts_str, &s->dts_expr },
    } };
    uint64_t result, num, den, user, pre;
    if (!vive_bsf_setts_prepare((uintptr_t)ctx, (uintptr_t)&parser, !!s->pts_str,
                                !!s->dts_str, AVERROR(ENOMEM), &result))
        return AVERROR_BUG;
    if (result)
        return (int)(int64_t)result;
    if (!vive_bsf_setts_config((uint8_t *)s->var_values, sizeof(s->var_values), HAVE_BIGENDIAN,
                               ctx->time_base_in.num, ctx->time_base_in.den,
                               ctx->time_base_out.num, ctx->time_base_out.den,
                               s->time_base.num, s->time_base.den, s->prescale,
                               ctx->par_in->sample_rate, &num, &den, &user, &pre)) {
        av_log(ctx, AV_LOG_ERROR, "Invalid value %d/%d specified for output timebase\n",
               s->time_base.num, s->time_base.den);
        return AVERROR_INVALIDDATA;
    }
    ctx->time_base_out = (AVRational){ num, den };
    s->user_outtb = user;
    s->prescale = pre;
    s->frame_number = 0;
    return 0;
}

static int setts_filter(AVBSFContext *ctx, AVPacket *pkt)
{
    SetTSContext *s = ctx->priv_data;
    uint64_t status, frame;
    if (!vive_bsf_setts_packet((uintptr_t)ctx, (uintptr_t)pkt, (uintptr_t)s->cur_pkt,
                               (uintptr_t)s->prev_inpkt, (uintptr_t)s->prev_outpkt,
                               (uint8_t *)s->var_values, sizeof(s->var_values), HAVE_BIGENDIAN,
                               s->frame_number, s->user_outtb, s->prescale,
                               ctx->time_base_in.num, ctx->time_base_in.den,
                               ctx->time_base_out.num, ctx->time_base_out.den,
                               AVERROR(EAGAIN), AVERROR_EOF, &status, &frame))
        return AVERROR_BUG;
    s->frame_number = frame;
    return (int)(int64_t)status;
}
