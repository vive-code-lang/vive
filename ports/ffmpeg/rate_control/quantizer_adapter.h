/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg libavcodec/ratecontrol.c, Copyright (c) 2002–2004 Michael Niedermayer. */
#ifndef VIVE_FFMPEG_RC_QUANTIZER_ADAPTER_H
#define VIVE_FFMPEG_RC_QUANTIZER_ADAPTER_H
#include "libavutil/avassert.h"
#include "libavutil/intfloat.h"
#include "vive_rate_control.h"

static inline MPVMainEncContext *rcq_owner(uint64_t owner)
{
    return (MPVMainEncContext *)(uintptr_t)owner;
}

bool rcq_buffer(uint64_t owner, uint64_t *size, uint64_t *minimum, uint64_t *maximum, uint64_t *index)
{
    const MPVMainEncContext *m = rcq_owner(owner);
    const AVCodecContext *a = m->s.c.avctx;
    *size = a->rc_buffer_size;
    *minimum = a->rc_min_rate;
    *maximum = a->rc_max_rate;
    *index = av_double2int(m->rc_context.buffer_index);
    return true;
}

bool rcq_options(uint64_t owner, uint64_t *frequency, uint64_t *amplitude, uint64_t *squish,
                 uint64_t *aggression, uint64_t *minimum_use, uint64_t *maximum_use)
{
    const MPVMainEncContext *m = rcq_owner(owner);
    const RateControlContext *r = &m->rc_context;
    *frequency = r->qmod_freq;
    *amplitude = av_double2int(r->qmod_amp);
    *squish = av_float2int(r->qsquish);
    *aggression = av_double2int(r->buffer_aggressivity);
    *minimum_use = av_double2int(m->s.c.avctx->rc_min_vbv_overflow_use);
    *maximum_use = av_double2int(m->s.c.avctx->rc_max_available_vbv_use);
    return true;
}

bool rcq_limit_log(uint64_t owner, uint64_t q, uint64_t limit)
{
    AVCodecContext *a = rcq_owner(owner)->s.c.avctx;
    if (a->debug & FF_DEBUG_RC)
        av_log(a, AV_LOG_DEBUG, "limiting QP %f -> %f\n", av_int2double(q), av_int2double(limit));
    return true;
}

bool rcq_quant_log(uint64_t owner, uint64_t q, uint64_t max_rate, uint64_t min_rate,
                   uint64_t capacity, uint64_t index, uint64_t aggression)
{
    ff_dlog(rcq_owner(owner)->s.c.avctx, "q:%f max:%f min:%f size:%f index:%f agr:%f\n",
            av_int2double(q), av_int2double(max_rate), av_int2double(min_rate),
            av_int2double(capacity), av_int2double(index), av_int2double(aggression));
    return true;
}

bool rcq_vbv_log(uint64_t owner, uint64_t size, uint64_t index, uint64_t frame, uint64_t min_rate, uint64_t max_rate)
{
    ff_dlog(rcq_owner(owner)->s.c.avctx, "%d %f %d %f %f\n", (int)size, av_int2double(index),
            (int)frame, av_int2double(min_rate), av_int2double(max_rate));
    return true;
}

bool rcq_store_index(uint64_t owner, uint64_t index)
{
    rcq_owner(owner)->rc_context.buffer_index = av_int2double(index);
    return true;
}

bool rcq_underflow_log(uint64_t owner, uint64_t exhausted)
{
    AVCodecContext *a = rcq_owner(owner)->s.c.avctx;
    av_log(a, AV_LOG_ERROR, "rc buffer underflow\n");
    if (exhausted)
        av_log(a, AV_LOG_ERROR, "max bitrate possibly too small or try trellis with large lmax or increase qmax\n");
    return true;
}

bool rcq_stuffing_log(uint64_t owner, uint64_t amount)
{
    AVCodecContext *a = rcq_owner(owner)->s.c.avctx;
    if (a->debug & FF_DEBUG_RC)
        av_log(a, AV_LOG_DEBUG, "stuffing %d bytes\n", (int)amount);
    return true;
}

static AVRational get_fpsQ(AVCodecContext *a)
{
    uint64_t n, d;
    av_assert0(vive_mpeg_rc_fps_q(a->framerate.num, a->framerate.den, a->time_base.num,
                                  a->time_base.den, &n, &d));
    return (AVRational){ (int)n, (int)d };
}

static double get_fps(AVCodecContext *a)
{
    const AVRational fps = get_fpsQ(a);
    uint64_t value;
    av_assert0(vive_mpeg_rc_fps(fps.num, fps.den, &value));
    return av_int2double(value);
}

#include "equation_adapter.h"

static double get_diff_limited_q(MPVMainEncContext *m, const RateControlEntry *rce, double q)
{
    const AVCodecContext *a = m->s.c.avctx;
    RateControlContext *r = &m->rc_context;
    const int kind = rce->new_pict_type;
    uint64_t result, last;
    av_assert0(vive_mpeg_rc_limit_delta(av_double2int(q), kind, r->last_non_b_pict_type,
        av_double2int(r->last_qscale_for[AV_PICTURE_TYPE_P]),
        av_double2int(r->last_qscale_for[r->last_non_b_pict_type]),
        av_double2int(r->last_qscale_for[kind]), av_double2int(a->i_quant_factor),
        av_double2int(a->i_quant_offset), av_double2int(a->b_quant_factor),
        av_double2int(a->b_quant_offset), a->max_qdiff, &result, &last));
    r->last_qscale_for[kind] = av_int2double(result);
    r->last_non_b_pict_type = (int)last;
    return r->last_qscale_for[kind];
}

static void get_qminmax(int *minimum, int *maximum, MPVMainEncContext *const m, int kind)
{
    const AVCodecContext *a = m->s.c.avctx;
    const int qmin = m->lmin, qmax = m->lmax;
    uint64_t lo, hi;
    av_assert0(qmin <= qmax);
    av_assert0(vive_mpeg_rc_quant_limits(qmin, qmax, kind, av_float2int(a->i_quant_factor),
        av_float2int(a->i_quant_offset), av_float2int(a->b_quant_factor), av_float2int(a->b_quant_offset),
        &lo, &hi));
    *minimum = (int)lo;
    *maximum = (int)hi;
}

static double modify_qscale(MPVMainEncContext *const m, const RateControlEntry *rce, double q, int frame)
{
    const double fps = get_fps(m->s.c.avctx);
    int minimum, maximum;
    uint64_t result;
    get_qminmax(&minimum, &maximum, m, rce->new_pict_type);
    av_assert0(vive_mpeg_rc_modify_quant((uintptr_t)m, (uintptr_t)rce, av_double2int(q), frame,
        rce->new_pict_type, av_double2int(fps), minimum, maximum, &result));
    return av_int2double(result);
}

int ff_vbv_update(MPVMainEncContext *m, int frame_size)
{
    AVCodecContext *a = m->s.c.avctx;
    uint64_t stuffing;
    av_assert0(vive_mpeg_rc_vbv_update((uintptr_t)m, frame_size, av_double2int(get_fps(a)),
        m->s.c.qscale, a->qmax, m->s.c.codec_id == AV_CODEC_ID_MPEG4, &stuffing));
    return (int)stuffing;
}
#endif
