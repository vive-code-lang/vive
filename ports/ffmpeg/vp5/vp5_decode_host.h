/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg VP5, Copyright (C) 2006 Aurelien Jacobs <aurel@gnuage.org>. */
#include "vp5_adapter.h"
#include "libavutil/avassert.h"

typedef struct {
    VP56Context *ctx;
    const uint8_t *data;
    int size;
} VP5Packet;

bool ff_vp5_begin(uint64_t job, uint64_t *status)
{
    const VP5Packet *p = (void *)(uintptr_t)job;
    *status = (int64_t)ff_vpx_init_range_decoder(&p->ctx->c, p->data, p->size);
    return true;
}

bool ff_vp5_symbol(uint64_t coder, uint64_t probability, uint64_t *bit)
{
    *bit = vpx_rac_get_prob_branchy((VPXRangeCoder *)(uintptr_t)coder, probability);
    return true;
}

bool ff_vp5_range_end(uint64_t coder, uint64_t *ended)
{
    *ended = vpx_rac_is_end((VPXRangeCoder *)(uintptr_t)coder);
    return true;
}

bool ff_vp5_key(uint64_t context, uint64_t key)
{
    VP56Context *s = (void *)(uintptr_t)context;
    AVFrame *p = s->frames[VP56_FRAME_CURRENT];
    p->flags = (p->flags & ~AV_FRAME_FLAG_KEY) | (key ? AV_FRAME_FLAG_KEY : 0);
    return true;
}

bool ff_vp5_quantize(uint64_t context, uint64_t quant)
{
    ff_vp56_init_dequant((VP56Context *)(uintptr_t)context, quant);
    return true;
}

bool ff_vp5_interlaced(uint64_t context, uint64_t field)
{
    ((VP56Context *)(uintptr_t)context)->interlaced = field;
    return true;
}

bool ff_vp5_wrong_size(uint64_t context, uint64_t width, uint64_t height)
{
    VP56Context *s = (void *)(uintptr_t)context;
    av_log(s->avctx, AV_LOG_ERROR, "Invalid size %dx%d\n", (int)width, (int)height);
    return true;
}

bool ff_vp5_resize(uint64_t context, uint64_t width, uint64_t height, uint64_t *status)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *status = (int64_t)ff_set_dimensions(s->avctx, width, height);
    return true;
}

bool ff_vp5_exhausted(uint64_t context)
{
    VP56Context *s = (void *)(uintptr_t)context;
    av_log(s->avctx, AV_LOG_ERROR, "End of AC stream reached in vp5_parse_coeff\n");
    return true;
}

bool ff_vp5_above(uint64_t context, uint64_t block, uint64_t *dc)
{
    VP56Context *s = (void *)(uintptr_t)context;
    *dc = s->above_blocks[s->above_block_idx[block]].not_null_dc;
    return true;
}

bool ff_vp5_finish(uint64_t context, uint64_t block, uint64_t dc, uint64_t selector)
{
    VP56Context *s = (void *)(uintptr_t)context;
    s->above_blocks[s->above_block_idx[block]].not_null_dc = dc;
    s->idct_selector[block] = selector;
    return true;
}

#define VP5_RW(member) (uint8_t *)(member), sizeof(member)
#define VP5_RO(member) (const uint8_t *)(member), sizeof(member)

static int vp5_parse_header(VP56Context *s, const uint8_t *buf, int buf_size)
{
    VP5Packet packet = { s, buf, buf_size };
    uint64_t status;
    return vive_vp5_header((uintptr_t)&packet, (uintptr_t)s, (uintptr_t)&s->c, !!s->macroblocks,
                           s->avctx->coded_width, s->avctx->coded_height, AVERROR_INVALIDDATA, &status) ?
           (int)(int64_t)status : AVERROR_BUG;
}

static void vp5_parse_vector_adjustment(VP56Context *s, VP56mv *v)
{
    const VP56Model *m = s->modelp;
    uint64_t x, y;
    av_assert0(vive_vp5_vector((uintptr_t)&s->c, VP5_RO(m->vector_sig), VP5_RO(m->vector_dct),
                              VP5_RO(m->vector_pdi), VP5_RO(m->vector_pdv), &x, &y));
    *v = (VP56mv){ (int16_t)x, (int16_t)y };
}

static void vp5_parse_vector_models(VP56Context *s)
{
    VP56Model *m = s->modelp;
    av_assert0(vive_vp5_vector_model((uintptr_t)&s->c, VP5_RW(m->vector_sig), VP5_RW(m->vector_dct),
                                    VP5_RW(m->vector_pdi), VP5_RW(m->vector_pdv)));
}

static int vp5_parse_coeff_models(VP56Context *s)
{
    VP56Model *m = s->modelp;
    uint8_t inherited[11];
    return vive_vp5_coefficient_model((uintptr_t)&s->c, !!(s->frames[VP56_FRAME_CURRENT]->flags & AV_FRAME_FLAG_KEY),
                                      VP5_RW(m->coeff_dccv), VP5_RW(m->coeff_ract), VP5_RW(m->coeff_dcct),
                                      VP5_RW(m->coeff_acct), VP5_RW(inherited)) ? 0 : AVERROR_BUG;
}

static int vp5_parse_coeff(VP56Context *s)
{
    uint64_t status;
    return vive_vp5_coefficients((uintptr_t)s, (uintptr_t)&s->c, (const uint8_t *)s->modelp,
                                 sizeof(*s->modelp), offsetof(VP56Model, coeff_dccv), offsetof(VP56Model, coeff_dcct),
                                 offsetof(VP56Model, coeff_ract), offsetof(VP56Model, coeff_acct),
                                 VP5_RW(s->coeff_ctx), VP5_RW(s->coeff_ctx_last), VP5_RO(s->idct_scantable),
                                 VP5_RW(s->block_coeff), s->dequant_ac, HAVE_BIGENDIAN, AVERROR_INVALIDDATA, &status) ?
           (int)(int64_t)status : AVERROR_BUG;
}

static void vp5_default_models_init(VP56Context *s)
{
    VP56Model *m = s->modelp;
    av_assert0(vive_vp5_defaults(VP5_RW(m->vector_sig), VP5_RW(m->vector_dct), VP5_RW(m->vector_pdi),
                                 VP5_RW(m->vector_pdv), VP5_RW(m->mb_types_stats),
                                 VP5_RO(ff_vp56_def_mb_types_stats)));
}

#undef VP5_RO
#undef VP5_RW
