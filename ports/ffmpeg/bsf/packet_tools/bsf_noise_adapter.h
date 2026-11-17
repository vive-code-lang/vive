/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_bsf_tools.h>
#include "libavutil/intfloat.h"

typedef struct {
    AVBSFContext *ctx;
    NoiseContext *state;
    AVPacket *packet;
    int error;
} NoiseCall;

static NoiseCall *noise_call(uint64_t ref)
{
    return (NoiseCall *)(uintptr_t)ref;
}

bool ff_vive_noise_wrapped(uint64_t ref)
{
    NoiseCall *op = noise_call(ref);
    av_log(op->ctx, AV_LOG_ERROR, "Wrapped AVFrame noising is unsupported\n");
    op->error = AVERROR_PATCHWELCOME;
    return false;
}

bool ff_vive_noise_prefer_expression(uint64_t ref)
{
    NoiseCall *op = noise_call(ref);
    av_log(op->ctx, AV_LOG_WARNING, "Both drop '%s' and dropamount=%d set. Ignoring dropamount.\n",
           op->state->drop_str, op->state->dropamount);
    op->state->dropamount = 0;
    return true;
}

bool ff_vive_noise_parse(uint64_t ref, uint64_t source)
{
    NoiseCall *op = noise_call(ref);
    NoiseContext *s = op->state;
    const char *sources[] = { s->amount_str, "-1", "0", s->drop_str };
    AVExpr **expr = source == 3 ? &s->drop_pexpr : &s->amount_pexpr;
    op->error = av_expr_parse(expr, sources[source], var_names, NULL, NULL, NULL, NULL, 0, op->ctx);
    if (op->error < 0)
        av_log(op->ctx, AV_LOG_ERROR, "Error in parsing expr for %s: %s\n",
               source == 3 ? "drop" : "amount", sources[source]);
    return op->error >= 0;
}

static int noise_init(AVBSFContext *ctx)
{
    NoiseContext *s = ctx->priv_data;
    NoiseCall op = { ctx, s, NULL, AVERROR_INVALIDDATA };
    if (!vive_bsf_noise_init((uintptr_t)&op, (uint8_t *)s->amount_str,
                             s->amount_str ? strlen(s->amount_str) : 0, !!s->amount_str,
                             !!s->drop_str, s->dropamount, ctx->par_in->codec_id == AV_CODEC_ID_WRAPPED_AVFRAME))
        return op.error;
    s->var_values[VAR_TB] = ctx->time_base_out.den ? av_q2d(ctx->time_base_out) : 0;
    s->var_values[VAR_NOPTS] = s->var_values[VAR_STARTPTS] = s->var_values[VAR_STARTDTS] = AV_NOPTS_VALUE;
    s->var_values[VAR_STATE] = 0;
    return 0;
}

bool ff_vive_noise_variables(uint64_t ref, uint64_t index, uint64_t next, uint64_t pts, uint64_t dts)
{
    NoiseCall *op = noise_call(ref);
    NoiseContext *s = op->state;
    AVPacket *p = op->packet;
    double *vars = s->var_values;
    s->pkt_idx = next;
    vars[VAR_N] = index;
    vars[VAR_PTS] = p->pts;
    vars[VAR_DTS] = p->dts;
    vars[VAR_DURATION] = vars[VAR_D] = p->duration;
    vars[VAR_SIZE] = p->size;
    vars[VAR_KEY] = !!(p->flags & AV_PKT_FLAG_KEY);
    vars[VAR_POS] = p->pos;
    if (pts)
        vars[VAR_STARTPTS] = p->pts;
    if (dts)
        vars[VAR_STARTDTS] = p->dts;
    return true;
}

bool ff_vive_noise_evaluate(uint64_t ref, uint64_t dropping, uint64_t *bits)
{
    NoiseContext *s = noise_call(ref)->state;
    *bits = av_double2int(av_expr_eval(dropping ? s->drop_pexpr : s->amount_pexpr, s->var_values, NULL));
    return true;
}

bool ff_vive_noise_report(uint64_t ref, uint64_t amount, uint64_t dropping)
{
    NoiseCall *op = noise_call(ref);
    av_log(op->ctx, AV_LOG_VERBOSE, "Stream #%d packet %d pts %"PRId64" - amount %d drop %d\n",
           op->packet->stream_index, (unsigned)op->state->var_values[VAR_N], op->packet->pts,
           (int)amount, (int)dropping);
    return true;
}

bool ff_vive_noise_discard(uint64_t ref)
{
    av_packet_unref(noise_call(ref)->packet);
    return true;
}

bool ff_vive_noise_writable(uint64_t ref)
{
    NoiseCall *op = noise_call(ref);
    op->error = av_packet_make_writable(op->packet);
    return op->error >= 0;
}

bool ff_vive_noise_read(uint64_t ref, uint64_t state, uint64_t *next)
{
    AVPacket *p = noise_call(ref)->packet;
    return vive_bsf_noise_read(p->data, p->size, state, next);
}

bool ff_vive_noise_write(uint64_t ref, uint64_t state, uint64_t amount, uint64_t *next)
{
    AVPacket *p = noise_call(ref)->packet;
    return vive_bsf_noise_write(p->data, p->size, state, amount, next);
}

static int noise(AVBSFContext *ctx, AVPacket *pkt)
{
    NoiseContext *s = ctx->priv_data;
    NoiseCall op = { ctx, s, pkt, AVERROR_INVALIDDATA };
    uint64_t state, discarded;
    int ret = ff_bsf_get_packet_ref(ctx, pkt);
    if (ret < 0)
        return ret;
    if (!vive_bsf_noise_packet((uintptr_t)&op, s->pkt_idx, s->state, !!s->drop_str, s->dropamount,
                               s->var_values[VAR_STARTPTS] == AV_NOPTS_VALUE,
                               s->var_values[VAR_STARTDTS] == AV_NOPTS_VALUE, &state, &discarded)) {
        av_packet_unref(pkt);
        return op.error;
    }
    s->state = state;
    s->var_values[VAR_STATE] = s->state;
    return discarded ? AVERROR(EAGAIN) : 0;
}
