/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/ratecontrol.c, Copyright (c) 2002–2004 Michael Niedermayer. */
#ifndef VIVE_FFMPEG_RC_EQUATION_ADAPTER_H
#define VIVE_FFMPEG_RC_EQUATION_ADAPTER_H
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_rate_control.h"

static inline MPVMainEncContext *vreq_owner(uint64_t owner)
{
    return (MPVMainEncContext *)(uintptr_t)owner;
}

bool vreq_tex(uint64_t entry, uint64_t *scale, uint64_t *intra, uint64_t *inter)
{
    const RateControlEntry *r = (const RateControlEntry *)(uintptr_t)entry;
    *scale = av_float2int(r->qscale);
    *intra = r->i_tex_bits;
    *inter = r->p_tex_bits;
    return true;
}

bool vreq_picture(uint64_t entry, uint64_t *type, uint64_t *planned, uint64_t *motion,
                  uint64_t *forward, uint64_t *backward, uint64_t *intra,
                  uint64_t *mcvar, uint64_t *variance)
{
    const RateControlEntry *r = (const RateControlEntry *)(uintptr_t)entry;
    *type = r->pict_type;
    *planned = r->new_pict_type;
    *motion = r->mv_bits;
    *forward = r->f_code;
    *backward = r->b_code;
    *intra = r->i_count;
    *mcvar = r->mc_mb_var_sum;
    *variance = r->mb_var_sum;
    return true;
}

bool vreq_settings(uint64_t owner, uint64_t *mbs, uint64_t *compression, uint64_t *overrides)
{
    const MPVMainEncContext *m = vreq_owner(owner);
    *mbs = m->s.c.mb_num;
    *compression = av_float2int(m->s.c.avctx->qcompress);
    *overrides = m->s.c.avctx->rc_override_count;
    return true;
}

bool vreq_history(uint64_t owner, uint64_t type, uint64_t *count, uint64_t *qsum,
                  uint64_t *isum, uint64_t *psum)
{
    const RateControlContext *r = &vreq_owner(owner)->rc_context;
    *count = r->frame_count[type];
    *qsum = r->qscale_sum[type];
    *isum = r->i_cplx_sum[type];
    *psum = r->p_cplx_sum[type];
    return true;
}

bool vreq_evaluate(const uint8_t *values, size_t bytes, uint64_t owner, uint64_t entry, uint64_t *out)
{
    AVExpr *expr = vreq_owner(owner)->rc_context.rc_eq_eval;
    *out = av_double2int(av_expr_eval(expr, (const double *)values, (void *)(uintptr_t)entry));
    return true;
}

bool vreq_sum_read(uint64_t owner, uint64_t *sum)
{
    *sum = av_double2int(vreq_owner(owner)->rc_context.pass1_rc_eq_output_sum);
    return true;
}

bool vreq_sum_write(uint64_t owner, uint64_t sum)
{
    vreq_owner(owner)->rc_context.pass1_rc_eq_output_sum = av_int2double(sum);
    return true;
}

bool vreq_override(uint64_t owner, uint64_t index, uint64_t *first, uint64_t *last,
                   uint64_t *qscale, uint64_t *factor)
{
    const RcOverride *o = &vreq_owner(owner)->s.c.avctx->rc_override[index];
    *first = o->start_frame;
    *last = o->end_frame;
    *qscale = o->qscale;
    *factor = av_float2int(o->quality_factor);
    return true;
}

bool vreq_policy(uint64_t owner, uint64_t type, uint64_t *factor, uint64_t *offset)
{
    const AVCodecContext *a = vreq_owner(owner)->s.c.avctx;
    if (type == AV_PICTURE_TYPE_I) {
        *factor = av_float2int(a->i_quant_factor);
        *offset = av_float2int(a->i_quant_offset);
    } else {
        *factor = av_float2int(a->b_quant_factor);
        *offset = av_float2int(a->b_quant_offset);
    }
    return true;
}

bool vreq_report(uint64_t owner, uint64_t kind)
{
    if (kind == 2) {
        const MPVMainEncContext *m = vreq_owner(owner);
        av_log(m->s.c.avctx, AV_LOG_ERROR, "Error evaluating rc_eq \"%s\"\n", m->rc_context.rc_eq);
    } else {
        av_log(NULL, AV_LOG_ERROR, "%s", kind ? "bits<0.9\n" : "qp<=0.0\n");
    }
    return true;
}

static inline double vreq_ratio(const RateControlEntry *r, double x, int inverse)
{
    uint64_t out;
    av_assert0(vive_rc_quant_ratio((uintptr_t)r, av_double2int(x), inverse, &out));
    return av_int2double(out);
}

static inline double qp2bits(const RateControlEntry *r, double qp) { return vreq_ratio(r, qp, 0); }
static inline double bits2qp(const RateControlEntry *r, double bits) { return vreq_ratio(r, bits, 1); }
static double qp2bits_cb(void *entry, double qp) { return qp2bits(entry, qp); }
static double bits2qp_cb(void *entry, double bits) { return bits2qp(entry, bits); }

static double get_qscale(MPVMainEncContext *const m, RateControlEntry *r, double rate, int frame)
{
    double values[21];
    uint64_t out;
    av_assert0(vive_rc_equation((uint8_t *)values, sizeof(values), (uintptr_t)m, (uintptr_t)r,
                                av_double2int(rate), frame, HAVE_BIGENDIAN, &out));
    return av_int2double(out);
}
#endif
