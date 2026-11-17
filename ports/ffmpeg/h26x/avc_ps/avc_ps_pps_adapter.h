/* SPDX-License-Identifier: LGPL-2.1-or-later
 * FFmpeg picture parameter sets, Copyright (c) 2003 Michael Niedermayer.
 */
typedef struct AvcPpsCall {
    GetBitContext *gb;
    AVCodecContext *avctx;
    H264ParamSets *ps;
    PPS *pps;
} AvcPpsCall;

static AvcPpsCall *pps_call(uint64_t h) { return (AvcPpsCall *)(uintptr_t)h; }

static void pps_free(AVRefStructOpaque opaque, void *obj)
{
    PPS *pps = obj;
    av_refstruct_unref(&pps->sps);
}

bool ff_vive_avpps_new(uint64_t job, uint64_t *raw)
{
    AvcPpsCall *j = pps_call(job);
    j->pps = av_refstruct_alloc_ext(sizeof(*j->pps), 0, NULL, pps_free);
    *raw = (uintptr_t)j->pps;
    return j->pps != NULL;
}

bool ff_vive_avpps_free(uint64_t raw)
{
    PPS *pps = (PPS *)(uintptr_t)raw;
    av_refstruct_unref(&pps);
    return true;
}

bool ff_vive_avpps_input(uint64_t job, uint64_t *size, uint64_t *cap)
{
    AvcPpsCall *j = pps_call(job);
    *size = get_bits_bytesize(j->gb, 1);
    *cap = sizeof(j->pps->data);
    return true;
}

bool ff_vive_avpps_copy(uint64_t job, uint64_t size)
{
    AvcPpsCall *j = pps_call(job);
    memcpy(j->pps->data, j->gb->buffer, size);
    j->pps->data_size = size;
    return true;
}

bool ff_vive_avpps_append(uint64_t job, uint64_t size, uint64_t byte)
{
    PPS *p = pps_call(job)->pps;
    p->data[size] = byte;
    p->data_size = size + 1;
    return true;
}

bool ff_vive_avpps_ids(uint64_t job, uint64_t id, uint64_t seq)
{
    PPS *p = pps_call(job)->pps;
    p->pps_id = id;
    p->sps_id = seq;
    return true;
}

bool ff_vive_avpps_bind(uint64_t job, uint64_t seq, uint64_t *depth, uint64_t *profile, uint64_t *constraints)
{
    AvcPpsCall *j = pps_call(job);
    const SPS *s = j->ps->sps_list[seq];
    if (!s)
        return false;
    j->pps->sps = av_refstruct_ref_c(s);
    *depth = s->bit_depth_luma;
    *profile = s->profile_idc;
    *constraints = s->constraint_set_flags;
    return true;
}

bool ff_vive_avpps_header(uint64_t job, uint64_t cabac, uint64_t order, uint64_t groups)
{
    PPS *p = pps_call(job)->pps;
    p->cabac = cabac;
    p->pic_order_present = order;
    p->slice_group_count = groups;
    return true;
}

bool ff_vive_avpps_map_type(uint64_t job, uint64_t value)
{
    pps_call(job)->pps->mb_slice_group_map_type = value;
    return true;
}

bool ff_vive_avpps_refs(uint64_t job, uint64_t a, uint64_t b)
{
    PPS *p = pps_call(job)->pps;
    p->ref_count[0] = a;
    p->ref_count[1] = b;
    return true;
}

bool ff_vive_avpps_weights(uint64_t job, uint64_t pred, uint64_t bi, uint64_t qp, uint64_t qs, uint64_t chroma)
{
    PPS *p = pps_call(job)->pps;
    p->weighted_pred = pred;
    p->weighted_bipred_idc = bi;
    p->init_qp = qp;
    p->init_qs = qs;
    p->chroma_qp_index_offset[0] = chroma;
    return true;
}

bool ff_vive_avpps_flags(uint64_t job, uint64_t deblock, uint64_t intra, uint64_t redundant)
{
    PPS *p = pps_call(job)->pps;
    p->deblocking_filter_parameters_present = deblock;
    p->constrained_intra_pred = intra;
    p->redundant_pic_cnt_present = redundant;
    return true;
}

bool ff_vive_avpps_inherit(uint64_t job)
{
    PPS *p = pps_call(job)->pps;
    memcpy(p->scaling_matrix4, p->sps->scaling_matrix4, sizeof(p->scaling_matrix4));
    memcpy(p->scaling_matrix8, p->sps->scaling_matrix8, sizeof(p->scaling_matrix8));
    return true;
}

bool ff_vive_avpps_transform(uint64_t job, uint64_t transform, uint64_t present)
{
    PPS *p = pps_call(job)->pps;
    p->transform_8x8_mode = transform;
    p->pic_scaling_matrix_present_flag = present;
    return true;
}

bool ff_vive_avpps_scaling(uint64_t job, uint64_t at, uint64_t *after, uint64_t *status)
{
    AvcPpsCall *j = pps_call(job);
    PPS *p = j->pps;
    ff_vive_h26x_at(j->gb, at);
    *status = decode_scaling_matrices(j->gb, p->sps, p, 0, p->pic_scaling_matrix_present_flag,
                                      &p->pic_scaling_matrix_present_mask, p->scaling_matrix4, p->scaling_matrix8);
    *after = get_bits_count(j->gb);
    return true;
}

bool ff_vive_avpps_second(uint64_t job, uint64_t value)
{
    pps_call(job)->pps->chroma_qp_index_offset[1] = value;
    return true;
}

bool ff_vive_avpps_qp(uint64_t job, uint64_t target, uint64_t offset, uint64_t depth)
{
    PPS *p = pps_call(job)->pps;
    return vive_avc_ps_chroma_qp(p->chroma_qp_table[target], sizeof(p->chroma_qp_table[target]), depth, offset);
}

bool ff_vive_avpps_dequant(uint64_t job)
{
    return avc_bind_dequant(pps_call(job)->pps);
}

bool ff_vive_avpps_diff(uint64_t job, uint64_t value)
{
    pps_call(job)->pps->chroma_qp_diff = value;
    return true;
}

bool ff_vive_avpps_report(uint64_t job, uint64_t event, uint64_t a, uint64_t b)
{
    AvcPpsCall *j = pps_call(job);
    PPS *p = j->pps;
    switch (event) {
    case 0: av_log(j->avctx, AV_LOG_ERROR, "pps_id %u out of range\n", (unsigned)a); break;
    case 1: av_log(j->avctx, AV_LOG_DEBUG, "Truncating likely oversized PPS (%zu > %zu)\n", (size_t)a, (size_t)b); break;
    case 2: av_log(j->avctx, AV_LOG_ERROR, "sps_id %u out of range\n", (unsigned)a); break;
    case 3: av_log(j->avctx, AV_LOG_ERROR, "Invalid luma bit depth=%d\n", (int)a); break;
    case 4: avpriv_report_missing_feature(j->avctx, "Unimplemented luma bit depth=%d", (int)a); break;
    case 5: avpriv_report_missing_feature(j->avctx, "FMO"); break;
    case 6: av_log(j->avctx, AV_LOG_ERROR, "reference overflow (pps)\n"); break;
    case 7: av_log(j->avctx, AV_LOG_VERBOSE, "Current profile doesn't provide more RBSP data in PPS, skipping\n"); break;
    case 8:
        av_log(j->avctx, AV_LOG_DEBUG,
               "pps:%u sps:%u %s slice_groups:%d ref:%u/%u %s qp:%d/%d/%d/%d %s %s %s %s\n",
               p->pps_id, p->sps_id, p->cabac ? "CABAC" : "CAVLC", p->slice_group_count,
               p->ref_count[0], p->ref_count[1], p->weighted_pred ? "weighted" : "", p->init_qp, p->init_qs,
               p->chroma_qp_index_offset[0], p->chroma_qp_index_offset[1],
               p->deblocking_filter_parameters_present ? "LPAR" : "", p->constrained_intra_pred ? "CONSTR" : "",
               p->redundant_pic_cnt_present ? "REDU" : "", p->transform_8x8_mode ? "8x8DCT" : "");
        break;
    }
    return true;
}

bool ff_vive_avpps_publish(uint64_t job, uint64_t raw, uint64_t id)
{
    AvcPpsCall *j = pps_call(job);
    remove_pps(j->ps, id);
    j->ps->pps_list[id] = (PPS *)(uintptr_t)raw;
    return true;
}

int ff_h264_decode_picture_parameter_set(GetBitContext *gb, AVCodecContext *avctx,
                                         H264ParamSets *ps, int bit_length)
{
    AvcPpsCall j = { .gb = gb, .avctx = avctx, .ps = ps };
    FFViveH26xBits r = ff_vive_h26x_bits(gb);
    uint64_t next, status;
    if (!vive_avc_ps_pps(r.data, r.bytes, (uintptr_t)&j, r.pos, r.limit, bit_length, MAX_PPS_COUNT, MAX_SPS_COUNT, AVERROR_INVALIDDATA,
                         AVERROR(ENOMEM), AVERROR_PATCHWELCOME, avctx->debug & FF_DEBUG_PICT_INFO, &next, &status))
        return AVERROR_BUG;
    ff_vive_h26x_at(gb, next);
    return (int)status;
}
