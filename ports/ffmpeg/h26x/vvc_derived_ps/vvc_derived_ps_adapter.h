/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_derived_ps.h"

typedef struct VVCPictureDerivation {
    VVCFrameParamSets *frame;
    VVCContext *decoder;
    const H266RawSlice *slice;
} VVCPictureDerivation;

static av_always_inline VVCPictureDerivation *vph(uint64_t job)
{
    return (VVCPictureDerivation *)(uintptr_t)job;
}

bool ff_vive_vph_raw(uint64_t job, uint64_t *sps, uint64_t *pps, uint64_t *ph, uint64_t *log)
{
    VVCPictureDerivation *p = vph(job);
    const H266RawSlice *s = p->slice;
    *sps = s->sps != NULL; *pps = s->pps != NULL; *ph = s->ph != NULL;
    *log = s->sps ? s->sps->sps_log2_ctu_size_minus5 : 0;
    return true;
}

bool ff_vive_vph_sps(uint64_t job, uint64_t clvss, uint64_t *status)
{
    VVCPictureDerivation *p = vph(job);
    *status = (uint32_t)decode_sps(&p->decoder->ps, p->decoder->avctx, p->slice->sps, clvss);
    return true;
}

bool ff_vive_vph_pps(uint64_t job, uint64_t *status)
{
    VVCPictureDerivation *p = vph(job);
    *status = (uint32_t)decode_pps(&p->decoder->ps, p->slice->pps);
    return true;
}

bool ff_vive_vph_reserved(uint64_t job)
{
    av_log(vph(job)->decoder->avctx, AV_LOG_ERROR, "CTU size > 128. \n");
    return true;
}

bool ff_vive_vph_recovery(uint64_t job, uint64_t flag)
{
    vph(job)->decoder->no_output_before_recovery_flag = flag;
    return true;
}

bool ff_vive_vph_bind(uint64_t job)
{
    VVCPictureDerivation *p = vph(job);
    VVCFrameParamSets *fps = p->frame;
    const VVCParamSets *ps = &p->decoder->ps;
    const H266RawPPS *rpps = p->slice->pps;
    av_refstruct_replace(&fps->sps, ps->sps_list[rpps->pps_seq_parameter_set_id]);
    av_refstruct_replace(&fps->pps, ps->pps_list[rpps->pps_pic_parameter_set_id]);
    fps->ph.r = p->slice->ph;
    av_refstruct_replace(&fps->ph.rref, p->slice->ph_ref);
    return true;
}

bool ff_vive_vph_modes(uint64_t job, uint64_t *affine, uint64_t *minus, uint64_t *sbtm, uint64_t *temporal, uint64_t *bits, uint64_t *previous, uint64_t *low, uint64_t *explicit_cycle, uint64_t *cycle)
{
    VVCPictureDerivation *p = vph(job);
    const H266RawSPS *r = p->frame->sps->r;
    const H266RawPictureHeader *ph = p->frame->ph.r;
    *affine = r->sps_affine_enabled_flag; *minus = r->sps_five_minus_max_num_subblock_merge_cand;
    *sbtm = r->sps_sbtmvp_enabled_flag; *temporal = ph->ph_temporal_mvp_enabled_flag;
    *bits = r->sps_log2_max_pic_order_cnt_lsb_minus4; *previous = p->decoder->poc_tid0;
    *low = ph->ph_pic_order_cnt_lsb; *explicit_cycle = ph->ph_poc_msb_cycle_present_flag;
    *cycle = ph->ph_poc_msb_cycle_val;
    return true;
}

bool ff_vive_vph_picture(uint64_t job, uint64_t merge, uint64_t poc)
{
    VVCPH *ph = &vph(job)->frame->ph;
    ph->max_num_subblock_merge_cand = merge; ph->poc = (int32_t)poc;
    return true;
}

bool ff_vive_vph_flags(uint64_t job, uint64_t *weights, uint64_t *vb, uint64_t *source, uint64_t *log, uint64_t *scaling, uint64_t *scale_id, uint64_t *lmcs, uint64_t *lmcs_id)
{
    VVCPictureDerivation *p = vph(job);
    const H266RawSPS *r = p->frame->sps->r;
    const H266RawPictureHeader *ph = p->frame->ph.r;
    *weights = p->frame->pps->r->pps_wp_info_in_ph_flag;
    *vb = r->sps_virtual_boundaries_enabled_flag; *source = r->sps_virtual_boundaries_present_flag;
    *log = r->sps_log2_ctu_size_minus5;
    *scaling = ph->ph_explicit_scaling_list_enabled_flag; *scale_id = ph->ph_scaling_list_aps_id;
    *lmcs = ph->ph_lmcs_enabled_flag; *lmcs_id = ph->ph_lmcs_aps_id;
    return true;
}

bool ff_vive_vph_weights(uint64_t job)
{
    VVCPH *ph = &vph(job)->frame->ph;
    pred_weight_table(&ph->pwt, &ph->r->ph_pred_weight_table);
    return true;
}

bool ff_vive_vph_scaling(uint64_t job, uint64_t id)
{
    VVCPictureDerivation *p = vph(job);
    av_refstruct_replace(&p->frame->sl, p->decoder->ps.scaling_list[id]);
    return true;
}

bool ff_vive_vph_lmcs(uint64_t job, uint64_t id, uint64_t *status)
{
    VVCPictureDerivation *p = vph(job);
    *status = (uint32_t)lmcs_derive_lut(&p->frame->lmcs, p->decoder->ps.lmcs_list[id], p->frame->sps->r);
    return true;
}

bool ff_vive_vph_bank_length(uint64_t job, uint64_t *count)
{
    *count = FF_ARRAY_ELEMS(vph(job)->frame->alf_list);
    return true;
}

bool ff_vive_vph_alf(uint64_t job, uint64_t i)
{
    VVCPictureDerivation *p = vph(job);
    av_refstruct_replace(&p->frame->alf_list[i], p->decoder->ps.alf_list[i]);
    return true;
}

bool ff_vive_vph_recover_state(uint64_t job, uint64_t *poc, uint64_t *present, uint64_t *count, uint64_t *original)
{
    VVCPictureDerivation *p = vph(job);
    const VVCPH *ph = &p->frame->ph;
    *poc = (uint32_t)ph->poc;
    *present = ph->r != NULL;
    *count = ph->r ? ph->r->ph_recovery_poc_cnt : 0;
    *original = (uint32_t)p->decoder->gdr_recovery_point_poc;
    return true;
}

bool ff_vive_vph_set_recover(uint64_t job, uint64_t poc)
{
    vph(job)->decoder->gdr_recovery_point_poc = (int32_t)poc;
    return true;
}

bool ff_vive_vph_boundary(uint64_t job, uint64_t axis, uint64_t use_sps, uint64_t ctb, uint64_t *valid)
{
    VVCFrameParamSets *fps = vph(job)->frame;
    VVCPH *ph = &fps->ph;
    const H266RawSPS *s = fps->sps->r;
    const H266RawPictureHeader *r = ph->r;
    struct Axis {
        const uint16_t *raw;
        uint8_t count;
    } input[2][2] = {
        {{r->ph_virtual_boundary_pos_x_minus1, r->ph_num_ver_virtual_boundaries},
         {r->ph_virtual_boundary_pos_y_minus1, r->ph_num_hor_virtual_boundaries}},
        {{s->sps_virtual_boundary_pos_x_minus1, s->sps_num_ver_virtual_boundaries},
         {s->sps_virtual_boundary_pos_y_minus1, s->sps_num_hor_virtual_boundaries}},
    };
    const struct Axis *a = &input[!!use_sps][axis];
    uint16_t *positions[] = {ph->vb_pos_x, ph->vb_pos_y};
    uint8_t *counts[] = {&ph->num_ver_vbs, &ph->num_hor_vbs};
    uint16_t extent[] = {fps->pps->r->pps_pic_width_in_luma_samples, fps->pps->r->pps_pic_height_in_luma_samples};
    if (!vive_vvc_ps_boundaries((const uint8_t *)a->raw, a->count * sizeof(uint16_t),
            (uint8_t *)positions[axis], sizeof(ph->vb_pos_x), a->count, extent[axis], ctb, HAVE_BIGENDIAN, valid))
        *valid = 0;
    if (*valid) *counts[axis] = a->count;
    return true;
}

int ff_vvc_decode_frame_ps(VVCFrameContext *fc, VVCContext *s)
{
    VVCPictureDerivation context = {&fc->ps, s, fc->slices[0]->ref};
    uint64_t status;
    av_assert0(vive_vvc_ps_frame((uintptr_t)&context, s->vcl_unit_type, s->no_output_before_recovery_flag,
                                 s->last_eos, (uint32_t)AVERROR_INVALIDDATA, (uint32_t)AVERROR_PATCHWELCOME, &status));
    return (int32_t)status;
}

typedef struct VVCRefSlots {
    uint8_t *start;
    size_t count, stride;
} VVCRefSlots;
bool ff_vive_vph_slots(uint64_t job, uint64_t bank, uint64_t *n)
{
    *n = ((VVCRefSlots *)(uintptr_t)job)[bank].count;
    return true;
}
bool ff_vive_vph_unref(uint64_t job, uint64_t bank, uint64_t i)
{
    const VVCRefSlots *s = &((const VVCRefSlots *)(uintptr_t)job)[bank];
    av_refstruct_unref(s->start + s->stride * i);
    return true;
}

#define VPH_ONE(x) { (uint8_t *)&(x), 1, sizeof(x) }
#define VPH_MANY(x) { (uint8_t *)(x), FF_ARRAY_ELEMS(x), sizeof((x)[0]) }
void ff_vvc_frame_ps_free(VVCFrameParamSets *fps)
{
    VVCRefSlots banks[] = { VPH_ONE(fps->sps), VPH_ONE(fps->pps), VPH_MANY(fps->alf_list),
                            VPH_ONE(fps->ph.rref), VPH_ONE(fps->sl) };
    av_assert0(vive_vvc_ps_release((uintptr_t)banks, 1));
}
void ff_vvc_ps_uninit(VVCParamSets *ps)
{
    VVCRefSlots banks[] = { VPH_MANY(ps->sps_list), VPH_MANY(ps->pps_list), VPH_MANY(ps->alf_list),
                            VPH_MANY(ps->lmcs_list), VPH_MANY(ps->scaling_list) };
    av_assert0(vive_vvc_ps_release((uintptr_t)banks, 0));
}
#undef VPH_MANY
#undef VPH_ONE
