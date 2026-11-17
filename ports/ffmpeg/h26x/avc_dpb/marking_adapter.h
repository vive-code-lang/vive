/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "marking_api.h"

static H264Context *avcm_ctx(uint64_t id) { return (H264Context *)(uintptr_t)id; }
static H264Picture *avcm_pic(uint64_t id) { return (H264Picture *)(uintptr_t)id; }

bool ff_avcm_settings(uint64_t ctx, uint64_t *sps, uint64_t *explicit_marking, uint64_t *debug,
                      uint64_t *strict, uint64_t *current, uint64_t *structure, uint64_t *first)
{
    const H264Context *h = avcm_ctx(ctx);
    *sps = h->ps.sps != NULL;
    *explicit_marking = h->explicit_ref_marking;
    *debug = !!(h->avctx->debug & FF_DEBUG_MMCO);
    *strict = !!(h->avctx->err_recognition & AV_EF_EXPLODE);
    *current = (uintptr_t)h->cur_pic_ptr;
    *structure = h->picture_structure;
    *first = h->first_field;
    return true;
}

bool ff_avcm_limits(uint64_t ctx, uint64_t *maximum, uint64_t *width)
{
    const SPS *sps = avcm_ctx(ctx)->ps.sps;
    *maximum = sps->ref_frame_count;
    *width = sps->log2_max_frame_num;
    return true;
}

bool ff_avcm_counts(uint64_t ctx, uint64_t *shorts, uint64_t *longs)
{
    *shorts = avcm_ctx(ctx)->short_ref_count;
    *longs = avcm_ctx(ctx)->long_ref_count;
    return true;
}

bool ff_avcm_short(uint64_t ctx, uint64_t i, uint64_t *out)
{
    *out = (uintptr_t)avcm_ctx(ctx)->short_ref[i];
    return true;
}

bool ff_avcm_long(uint64_t ctx, uint64_t i, uint64_t *out)
{
    *out = (uintptr_t)avcm_ctx(ctx)->long_ref[i];
    return true;
}

bool ff_avcm_picture(uint64_t ptr, uint64_t *num, uint64_t *ref, uint64_t *long_ref, uint64_t *gap)
{
    const H264Picture *pic = avcm_pic(ptr);
    *num = (uint32_t)pic->frame_num;
    *ref = pic->reference;
    *long_ref = pic->long_ref;
    *gap = pic->invalid_gap;
    return true;
}

bool ff_avcm_num_ops(uint64_t ctx, uint64_t *out)
{
    *out = avcm_ctx(ctx)->nb_mmco;
    return true;
}

bool ff_avcm_command(uint64_t ctx, uint64_t i, uint64_t *op, uint64_t *num, uint64_t *arg)
{
    const MMCO *cmd = &avcm_ctx(ctx)->mmco[i];
    *op = cmd->opcode;
    *num = (uint32_t)cmd->short_pic_num;
    *arg = (uint32_t)cmd->long_arg;
    return true;
}

bool ff_avcm_write_unused(uint64_t ctx, uint64_t i, uint64_t num)
{
    MMCO *cmd = &avcm_ctx(ctx)->mmco[i];
    cmd->opcode = MMCO_SHORT2UNUSED;
    cmd->short_pic_num = num;
    return true;
}

bool ff_avcm_set_num_ops(uint64_t ctx, uint64_t n)
{
    avcm_ctx(ctx)->nb_mmco = n;
    return true;
}

bool ff_avcm_extract(uint64_t ctx, uint64_t num, uint64_t *frame, uint64_t *parity)
{
    int structure;
    *frame = (uint32_t)pic_num_extract(avcm_ctx(ctx), num, &structure);
    *parity = structure;
    return true;
}

bool ff_avcm_find(uint64_t ctx, uint64_t frame, uint64_t *out, uint64_t *index)
{
    int i = 0;
    *out = (uintptr_t)find_short(avcm_ctx(ctx), frame, &i);
    *index = i;
    return true;
}

bool ff_avcm_remove_at(uint64_t ctx, uint64_t i)
{
    remove_short_at_index(avcm_ctx(ctx), i);
    return true;
}

bool ff_avcm_remove_short(uint64_t ctx, uint64_t frame, uint64_t mask, uint64_t *out)
{
    *out = (uintptr_t)remove_short(avcm_ctx(ctx), frame, mask);
    return true;
}

bool ff_avcm_remove_long(uint64_t ctx, uint64_t i, uint64_t mask)
{
    remove_long(avcm_ctx(ctx), i, mask);
    return true;
}

bool ff_avcm_put_long(uint64_t ctx, uint64_t i, uint64_t ptr)
{
    H264Context *h = avcm_ctx(ctx);
    H264Picture *pic = avcm_pic(ptr);
    h->long_ref[i] = pic;
    pic->long_ref = 1;
    h->long_ref_count++;
    return true;
}

bool ff_avcm_put_first(uint64_t ctx, uint64_t ptr)
{
    H264Context *h = avcm_ctx(ctx);
    memmove(h->short_ref + 1, h->short_ref, h->short_ref_count * sizeof(*h->short_ref));
    h->short_ref[0] = avcm_pic(ptr);
    h->short_ref_count++;
    return true;
}

bool ff_avcm_set_reference(uint64_t ptr, uint64_t ref)
{
    avcm_pic(ptr)->reference = ref;
    return true;
}

bool ff_avcm_reset(uint64_t ctx, uint64_t ptr)
{
    H264Context *h = avcm_ctx(ctx);
    H264Picture *pic = avcm_pic(ptr);
    h->poc.frame_num = pic->frame_num = 0;
    h->mmco_reset = pic->mmco_reset = 1;
    return true;
}

bool ff_avcm_recovery(uint64_t ctx, uint64_t *b, uint64_t *signalled, uint64_t *intra, uint64_t *count)
{
    const H264Context *h = avcm_ctx(ctx);
    *b = !!h->avctx->has_b_frames;
    *signalled = !!h->has_recovery_point;
    *intra = h->cur_pic_ptr->f->pict_type == AV_PICTURE_TYPE_I;
    *count = FF_ARRAY_ELEMS(h->ps.pps_list);
    return true;
}

bool ff_avcm_pps(uint64_t ctx, uint64_t i, uint64_t *l0, uint64_t *l1)
{
    const PPS *pps = avcm_ctx(ctx)->ps.pps_list[i];
    *l0 = pps ? pps->ref_count[0] : 0;
    *l1 = pps ? pps->ref_count[1] : 0;
    return true;
}

bool ff_avcm_mark_recovered(uint64_t ctx, uint64_t stream)
{
    H264Context *h = avcm_ctx(ctx);
    h->cur_pic_ptr->recovered |= FRAME_RECOVERED_HEURISTIC;
    if (stream)
        h->frame_recovered |= FRAME_RECOVERED_HEURISTIC;
    return true;
}

bool ff_avcm_report(uint64_t ctx, uint64_t message, uint64_t a, uint64_t b, uint64_t c)
{
    AVCodecContext *avctx = avcm_ctx(ctx)->avctx;
    switch (message) {
    case 0: av_log(avctx, AV_LOG_ERROR, "SPS is unset\n"); break;
    case 1: av_log(avctx, AV_LOG_DEBUG, "mmco:%d %d %d\n", (int)a, (int)b, (int)c); break;
    case 2: av_log(avctx, a ? AV_LOG_ERROR : AV_LOG_DEBUG, "mmco: unref short failure\n"); break;
    case 3: av_log(avctx, AV_LOG_DEBUG, "mmco: unref short %d count %d\n", (int)a, (int)b); break;
    case 4: av_log(avctx, AV_LOG_DEBUG, "mmco: unref long failure\n"); break;
    case 5: av_log(avctx, AV_LOG_ERROR, "mmco: cannot assign current picture to short and long at the same time\n"); break;
    case 6: av_log(avctx, AV_LOG_ERROR, "mmco: cannot assign current picture to 2 long term references\n"); break;
    case 7: av_log(avctx, AV_LOG_ERROR, "illegal short term reference assignment for second field in complementary field pair (first field is long term)\n"); break;
    case 8: av_log(avctx, AV_LOG_ERROR, "illegal short term buffer state detected\n"); break;
    case 9: av_log(avctx, AV_LOG_ERROR, "number of reference frames (%d+%d) exceeds max (%d; probably corrupt input), discarding one\n", (int)a, (int)b, (int)c); break;
    case 10: av_log(avctx, AV_LOG_DEBUG, "no mmco here\n"); break;
    }
    return true;
}

bool ff_avcm_print(uint64_t ctx)
{
    print_short_term(avcm_ctx(ctx));
    print_long_term(avcm_ctx(ctx));
    return true;
}

static int avc_execute_ref_pic_marking(H264Context *h)
{
    uint64_t invalid;
    if (!vive_avc_mark_refs((uintptr_t)h, (uint8_t *)h->last_pocs, sizeof(h->last_pocs),
                            HAVE_BIGENDIAN, &invalid))
        return AVERROR_BUG;
    return invalid ? AVERROR_INVALIDDATA : 0;
}
