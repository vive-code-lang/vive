/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "bit_context.h"

typedef struct {
    const H264Context *h;
    H264SliceContext *sl;
    const H2645NAL *nal;
    const PPS *pps;
} FFViveAvcHeader;

static inline FFViveAvcHeader *vvas_header(uint64_t job)
{
    return (FFViveAvcHeader *)(uintptr_t)job;
}

bool vvas_header_first_mb(uint64_t job, uint64_t address)
{
    vvas_header(job)->sl->first_mb_addr = address;
    return true;
}

bool vvas_header_mode(uint64_t job, uint64_t kind, uint64_t fixed)
{
    H264SliceContext *sl = vvas_header(job)->sl;
    sl->slice_type_fixed = fixed;
    sl->slice_type = kind;
    sl->slice_type_nos = kind & 3;
    return true;
}

bool vvas_header_pps_id(uint64_t job, uint64_t id)
{
    vvas_header(job)->sl->pps_id = id;
    return true;
}

bool vvas_header_find_pps(uint64_t job, uint64_t *found)
{
    FFViveAvcHeader *q = vvas_header(job);
    q->pps = q->h->ps.pps_list[q->sl->pps_id];
    *found = !!q->pps;
    return true;
}

bool vvas_header_shape_inputs(uint64_t job, uint64_t *width, uint64_t *only, uint64_t *direct, uint64_t *previous)
{
    FFViveAvcHeader *q = vvas_header(job);
    const SPS *sps = q->pps->sps;
    *width = sps->log2_max_frame_num;
    *only = sps->frame_mbs_only_flag;
    *direct = sps->direct_8x8_inference_flag;
    *previous = q->h->poc.frame_num;
    return true;
}

bool vvas_header_number(uint64_t job, uint64_t number)
{
    vvas_header(job)->sl->frame_num = number;
    return true;
}

bool vvas_header_reset_field(uint64_t job)
{
    vvas_header(job)->sl->mb_mbaff = 0;
    return true;
}

bool vvas_header_shape(uint64_t job, uint64_t structure, uint64_t current, uint64_t maximum)
{
    H264SliceContext *sl = vvas_header(job)->sl;
    sl->picture_structure = structure;
    sl->mb_field_decoding_flag = structure != PICT_FRAME;
    sl->curr_pic_num = current;
    sl->max_pic_num = maximum;
    return true;
}

bool vvas_header_idr(uint64_t job, uint64_t id)
{
    vvas_header(job)->sl->idr_pic_id = id;
    return true;
}

bool vvas_header_poc_inputs(uint64_t job, uint64_t *mode, uint64_t *width, uint64_t *present,
                            uint64_t *zero, uint64_t *redundant)
{
    const PPS *p = vvas_header(job)->pps;
    *mode = p->sps->poc_type;
    *width = p->sps->log2_max_poc_lsb;
    *present = p->pic_order_present;
    *zero = p->sps->delta_pic_order_always_zero_flag;
    *redundant = p->redundant_pic_cnt_present;
    return true;
}

bool vvas_header_poc(uint64_t job, uint64_t lsb, uint64_t bottom, uint64_t d0, uint64_t d1)
{
    H264SliceContext *sl = vvas_header(job)->sl;
    sl->poc_lsb = lsb;
    sl->delta_poc_bottom = bottom;
    sl->delta_poc[0] = d0;
    sl->delta_poc[1] = d1;
    return true;
}

bool vvas_header_redundancy(uint64_t job, uint64_t count)
{
    vvas_header(job)->sl->redundant_pic_count = count;
    return true;
}

bool vvas_header_spatial(uint64_t job, uint64_t value)
{
    vvas_header(job)->sl->direct_spatial_mv_pred = value;
    return true;
}

static inline FFViveAvcHeader *vvas_header_at(uint64_t job, uint64_t pos)
{
    FFViveAvcHeader *q = vvas_header(job);
    ff_vive_h26x_at(&q->sl->gb, pos);
    return q;
}

static inline bool vvas_header_result(FFViveAvcHeader *q, int code, uint64_t *next, uint64_t *result)
{
    *next = get_bits_count(&q->sl->gb);
    *result = code;
    return true;
}

bool vvas_header_reference_count(uint64_t job, uint64_t pos, uint64_t *next, uint64_t *result)
{
    FFViveAvcHeader *q = vvas_header_at(job, pos);
    H264SliceContext *sl = q->sl;
    return vvas_header_result(q, ff_h264_parse_ref_count(&sl->list_count, sl->ref_count, &sl->gb,
                              q->pps, sl->slice_type_nos, sl->picture_structure, q->h->avctx), next, result);
}

bool vvas_header_reorder(uint64_t job, uint64_t pos, uint64_t *next, uint64_t *result)
{
    FFViveAvcHeader *q = vvas_header_at(job, pos);
    return vvas_header_result(q, ff_h264_decode_ref_pic_list_reordering(q->sl, q->h->avctx), next, result);
}

bool vvas_header_reset_refs(uint64_t job)
{
    H264SliceContext *sl = vvas_header(job)->sl;
    sl->ref_count[0] = sl->ref_count[1] = 0;
    return true;
}

bool vvas_header_weight_inputs(uint64_t job, uint64_t *weighted, uint64_t *bipred)
{
    FFViveAvcHeader *q = vvas_header(job);
    H264PredWeightTable *weights = &q->sl->pwt;
    weights->use_weight = 0;
    weights->luma_weight_flag[0] = weights->luma_weight_flag[1] = 0;
    weights->chroma_weight_flag[0] = weights->chroma_weight_flag[1] = 0;
    *weighted = q->pps->weighted_pred;
    *bipred = q->pps->weighted_bipred_idc;
    return true;
}

bool vvas_header_weights(uint64_t job, uint64_t pos, uint64_t *next, uint64_t *result)
{
    FFViveAvcHeader *q = vvas_header_at(job, pos);
    H264SliceContext *sl = q->sl;
    return vvas_header_result(q, ff_h264_pred_weight_table(&sl->gb, q->pps->sps, sl->ref_count,
                              sl->slice_type_nos, &sl->pwt, sl->picture_structure, q->h->avctx), next, result);
}

bool vvas_header_reset_marking(uint64_t job)
{
    vvas_header(job)->sl->explicit_ref_marking = 0;
    return true;
}

bool vvas_header_marking(uint64_t job, uint64_t pos, uint64_t *next, uint64_t *result)
{
    FFViveAvcHeader *q = vvas_header_at(job, pos);
    return vvas_header_result(q, ff_h264_decode_ref_pic_marking(q->sl, &q->sl->gb, q->nal, q->h->avctx), next, result);
}

bool vvas_header_entropy_inputs(uint64_t job, uint64_t *cabac, uint64_t *init, uint64_t *depth)
{
    const PPS *pps = vvas_header(job)->pps;
    *cabac = pps->cabac;
    *init = pps->init_qp;
    *depth = pps->sps->bit_depth_luma;
    return true;
}

bool vvas_header_model(uint64_t job, uint64_t id)
{
    vvas_header(job)->sl->cabac_init_idc = id;
    return true;
}

bool vvas_header_reset_delta(uint64_t job)
{
    vvas_header(job)->sl->last_qscale_diff = 0;
    return true;
}

bool vvas_header_qp(uint64_t job, uint64_t value)
{
    FFViveAvcHeader *q = vvas_header(job);
    q->sl->qscale = value;
    q->sl->chroma_qp[0] = get_chroma_qp(q->pps, 0, value);
    q->sl->chroma_qp[1] = get_chroma_qp(q->pps, 1, value);
    return true;
}

bool vvas_header_notice(uint64_t job, uint64_t pos, uint64_t reason, uint64_t a, uint64_t b)
{
    AVCodecContext *log = vvas_header_at(job, pos)->h->avctx;
    switch (reason) {
    case 0: av_log(log, AV_LOG_ERROR, "slice type %d too large at %d\n", (int)a, (int)b); break;
    case 1: av_log(log, AV_LOG_ERROR, "A non-intra slice in an IDR NAL unit.\n"); break;
    case 2: av_log(log, AV_LOG_ERROR, "pps_id %u out of range\n", (unsigned)a); break;
    case 3: av_log(log, AV_LOG_ERROR, "non-existing PPS %u referenced\n", (unsigned)a); break;
    case 4: av_log(log, AV_LOG_ERROR, "Frame num change from %d to %d\n", (int)a, (int)b); break;
    case 5: av_log(log, AV_LOG_ERROR, "This stream was generated by a broken encoder, invalid 8x8 inference\n"); break;
    case 6: av_log(log, AV_LOG_WARNING, "idr_pic_id is invalid\n"); break;
    case 7: av_log(log, AV_LOG_ERROR, "cabac_init_idc %u overflow\n", (unsigned)a); break;
    case 8: av_log(log, AV_LOG_ERROR, "QP %u out of range\n", (unsigned)a); break;
    }
    return true;
}

static int ff_vive_avc_header(const H264Context *h, H264SliceContext *sl, const H2645NAL *nal)
{
    FFViveAvcHeader q = { h, sl, nal };
    const FFViveH26xBits bits = ff_vive_h26x_bits(&sl->gb);
    uint64_t finish, result;
    int first = sl == h->slice_ctx && !h->current_slice;
    if (first)
        av_assert0(!h->setup_finished);
    if (!vive_avc_slice_header(bits.data, bits.bytes, (uintptr_t)&q, bits.pos, bits.limit, nal->type,
                              nal->ref_idc, first, !!(h->avctx->err_recognition & AV_EF_EXPLODE),
                              AVERROR_INVALIDDATA, &finish, &result))
        return AVERROR_INVALIDDATA;
    ff_vive_h26x_at(&sl->gb, finish);
    return (int)result;
}
