/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_ctu_inter.h>
#include <vvc_mv_field.h>

typedef struct VCIJob {
    VVCLocalContext *lc;
    MvField chosen;
} VCIJob;

static av_always_inline VCIJob *vci_job(uint64_t handle) { return (VCIJob *)(uintptr_t)handle; }
static av_always_inline VVCLocalContext *vci_lc(uint64_t handle) { return vci_job(handle)->lc; }
static av_always_inline PredictionUnit *vci_pu(uint64_t handle) { return &vci_lc(handle)->cu->pu; }

#define VCI_READ0(name, reader) \
    bool ff_vci_##name(uint64_t j, uint64_t *v) { *v = reader(vci_lc(j)); return true; }
#define VCI_READ1(name, reader) \
    bool ff_vci_##name(uint64_t j, uint64_t arg, uint64_t *v) { *v = reader(vci_lc(j), arg); return true; }
#define VCI_SET(name, field) \
    bool ff_vci_##name(uint64_t j, uint64_t v) { vci_lc(j)->cu->field = v; return true; }
VCI_READ0(read_general, ff_vvc_general_merge_flag)
VCI_READ0(subblock_flag, ff_vvc_merge_subblock_flag)
VCI_READ1(subblock_idx, ff_vvc_merge_subblock_idx)
VCI_READ1(regular_flag, ff_vvc_regular_merge_flag)
VCI_READ0(ciip_flag, ff_vvc_ciip_flag)
VCI_READ0(mmvd_flag, ff_vvc_mmvd_merge_flag)
VCI_READ0(mmvd_cand, ff_vvc_mmvd_cand_flag)
VCI_READ0(merge_idx, ff_vvc_merge_idx)
VCI_READ0(gpm_part, ff_vvc_merge_gpm_partition_idx)
VCI_READ1(gpm_idx, ff_vvc_merge_gpm_idx)
VCI_READ0(abs0, ff_vvc_abs_mvd_greater0_flag)
VCI_READ0(abs1, ff_vvc_abs_mvd_greater1_flag)
VCI_READ0(abs_more, ff_vvc_abs_mvd_minus2)
VCI_READ0(sign, ff_vvc_mvd_sign_flag)
VCI_READ1(pred_flag, ff_vvc_pred_flag)
VCI_READ0(affine_flag, ff_vvc_inter_affine_flag)
VCI_READ0(affine_type, ff_vvc_cu_affine_type_flag)
VCI_READ0(sym_flag, ff_vvc_sym_mvd_flag)
VCI_READ1(ref_idx, ff_vvc_ref_idx_lx)
VCI_READ0(mvp_flag, ff_vvc_mvp_lx_flag)
VCI_READ0(no_backward, ff_vvc_no_backward_pred_flag)
VCI_READ1(bcw, ff_vvc_bcw_idx)
VCI_SET(set_general, pu.general_merge_flag)
VCI_SET(set_subblock, pu.merge_subblock_flag)
VCI_SET(set_ciip, ciip_flag)
VCI_SET(set_mmvd, pu.mmvd_merge_flag)
VCI_SET(set_pred, pu.mi.pred_flag)
VCI_SET(set_sym, pu.sym_mvd_flag)
VCI_SET(set_model, pu.mi.motion_model_idc)
VCI_SET(halfpel, pu.mi.hpel_if_idx)
VCI_SET(set_bcw, pu.mi.bcw_idx)
VCI_SET(mark_gpm, pu.merge_gpm_flag)
VCI_SET(set_partition, pu.gpm_partition_idx)
#undef VCI_READ0
#undef VCI_READ1
#undef VCI_SET

bool ff_vci_shape(uint64_t j, uint64_t *mode, uint64_t *skip, uint64_t *w, uint64_t *h)
{
    const CodingUnit *cu = vci_lc(j)->cu;
    *mode = cu->pred_mode; *skip = cu->skip_flag; *w = cu->cb_width; *h = cu->cb_height;
    return true;
}

bool ff_vci_merge_limits(uint64_t j, uint64_t *count, uint64_t *ibc, uint64_t *gpm, uint64_t *subblocks)
{
    const VVCFrameContext *fc = vci_lc(j)->fc;
    const VVCSPS *s = fc->ps.sps;
    *count = s->max_num_merge_cand; *ibc = s->max_num_ibc_merge_cand;
    *gpm = s->max_num_gpm_merge_cand; *subblocks = fc->ps.ph.max_num_subblock_merge_cand;
    return true;
}

bool ff_vci_merge_features(uint64_t j, uint64_t *mmvd, uint64_t *fullpel,
                           uint64_t *ciip, uint64_t *gpm, uint64_t *bi)
{
    const VVCLocalContext *lc = vci_lc(j);
    const H266RawSPS *s = lc->fc->ps.sps->r;
    *mmvd = s->sps_mmvd_enabled_flag; *fullpel = lc->fc->ps.ph.r->ph_mmvd_fullpel_only_flag;
    *ciip = s->sps_ciip_enabled_flag; *gpm = s->sps_gpm_enabled_flag; *bi = IS_B(lc->sc->sh.r);
    return true;
}

bool ff_vci_merge_initial(uint64_t j, uint64_t *subblock, uint64_t *mmvd)
{
    const PredictionUnit *pu = vci_pu(j);
    *subblock = pu->merge_subblock_flag; *mmvd = pu->mmvd_merge_flag;
    return true;
}

bool ff_vci_start_merge(uint64_t j, uint64_t gpm, uint64_t subblocks)
{
    PredictionUnit *pu = vci_pu(j);
    pu->merge_gpm_flag = gpm;
    pu->mi.num_sb_x = pu->mi.num_sb_y = subblocks;
    return true;
}

bool ff_vci_subblock_motion(uint64_t j, uint64_t idx)
{
    ff_vvc_sb_mv_merge_mode(vci_lc(j), idx, vci_pu(j));
    return true;
}

bool ff_vci_mmvd_offset(uint64_t j, uint64_t fullpel, uint64_t *x, uint64_t *y)
{
    Mv v;
    ff_vvc_mmvd_offset_coding(vci_lc(j), &v, fullpel);
    *x = v.x; *y = v.y;
    return true;
}

bool ff_vci_choose_motion(uint64_t j, uint64_t idx, uint64_t ciip)
{
    ff_vvc_luma_mv_merge_mode(vci_lc(j), idx, ciip, &vci_job(j)->chosen);
    return true;
}

bool ff_vci_field_header(uint64_t j, uint64_t *pred, uint64_t *bcw, uint64_t *hpel)
{
    const MvField *f = &vci_job(j)->chosen;
    *pred = f->pred_flag; *bcw = f->bcw_idx; *hpel = f->hpel_if_idx;
    return true;
}

bool ff_vci_field_header_set(uint64_t j, uint64_t pred, uint64_t bcw)
{
    MvField *f = &vci_job(j)->chosen;
    f->pred_flag = pred; f->bcw_idx = bcw;
    return true;
}

bool ff_vci_field_ref(uint64_t j, uint64_t l, uint64_t *poc, uint64_t *r, uint64_t *lt)
{
    const VVCLocalContext *lc = vci_lc(j);
    const VVCRefPic *ref = &lc->sc->rpl[l].refs[vci_job(j)->chosen.ref_idx[l]];
    *poc = lc->fc->ps.ph.poc; *r = ref->poc; *lt = ref->is_lt;
    return true;
}

bool ff_vci_field_lane(uint64_t j, uint64_t l, uint64_t *x, uint64_t *y, uint64_t *ref)
{
    const MvField *f = &vci_job(j)->chosen;
    *x = f->mv[l].x; *y = f->mv[l].y; *ref = f->ref_idx[l];
    return true;
}

bool ff_vci_field_put(uint64_t j, uint64_t l, uint64_t x, uint64_t y)
{
    vci_job(j)->chosen.mv[l] = (Mv){ (int32_t)x, (int32_t)y };
    return true;
}

bool ff_vci_store_field(uint64_t j)
{
    ff_vvc_store_mvf(vci_lc(j), &vci_job(j)->chosen);
    return true;
}

bool ff_vci_motion_header(uint64_t j, uint64_t pred, uint64_t bcw, uint64_t hpel)
{
    MotionInfo *mi = &vci_pu(j)->mi;
    mi->pred_flag = pred; mi->bcw_idx = bcw; mi->hpel_if_idx = hpel;
    return true;
}

bool ff_vci_motion_lane(uint64_t j, uint64_t l, uint64_t x, uint64_t y, uint64_t ref)
{
    MotionInfo *mi = &vci_pu(j)->mi;
    mi->mv[l][0] = (Mv){ (int32_t)x, (int32_t)y };
    mi->ref_idx[l] = ref;
    return true;
}

bool ff_vci_planar(uint64_t j)
{
    CodingUnit *cu = vci_lc(j)->cu;
    cu->intra_pred_mode_y = cu->intra_pred_mode_c = INTRA_PLANAR;
    cu->intra_luma_ref_idx = cu->intra_mip_flag = 0;
    return true;
}

bool ff_vci_gpm_motion(uint64_t j, uint64_t x, uint64_t y)
{
    const int indices[2] = { x, y };
    ff_vvc_luma_mv_merge_gpm(vci_lc(j), indices, vci_pu(j)->gpm_mv);
    return true;
}

bool ff_vci_store_gpm(uint64_t j)
{
    ff_vvc_store_gpm_mvf(vci_lc(j), vci_pu(j));
    return true;
}

bool ff_vci_merge_ibc(uint64_t j, uint64_t idx, uint64_t *status)
{
    *status = ff_vvc_luma_mv_merge_ibc(vci_lc(j), idx, &vci_pu(j)->mi.mv[L0][0]);
    return true;
}

bool ff_vci_store_motion(uint64_t j)
{
    ff_vvc_store_mv(vci_lc(j), &vci_pu(j)->mi);
    return true;
}

bool ff_vci_features(uint64_t j, uint64_t *bi, uint64_t *aff, uint64_t *six, uint64_t *sym,
                     uint64_t *zero, uint64_t *amvr, uint64_t *affine_amvr, uint64_t *bcw)
{
    const VVCLocalContext *lc = vci_lc(j);
    const H266RawSPS *s = lc->fc->ps.sps->r;
    *bi = IS_B(lc->sc->sh.r); *aff = s->sps_affine_enabled_flag; *six = s->sps_6param_affine_enabled_flag;
    *sym = s->sps_smvd_enabled_flag; *zero = lc->fc->ps.ph.r->ph_mvd_l1_zero_flag;
    *amvr = s->sps_amvr_enabled_flag; *affine_amvr = s->sps_affine_amvr_enabled_flag; *bcw = s->sps_bcw_enabled_flag;
    return true;
}

bool ff_vci_syntax_state(uint64_t j, uint64_t *aff, uint64_t *sym)
{
    const PredictionUnit *pu = vci_pu(j);
    *aff = pu->inter_affine_flag; *sym = pu->sym_mvd_flag;
    return true;
}

bool ff_vci_ref_config(uint64_t j, uint64_t l, uint64_t *active, uint64_t *sym)
{
    const VVCSH *sh = &vci_lc(j)->sc->sh;
    *active = sh->r->num_ref_idx_active[l]; *sym = sh->ref_idx_sym[l];
    return true;
}

bool ff_vci_ibc_limit(uint64_t j, uint64_t *v)
{
    *v = vci_lc(j)->fc->ps.sps->max_num_ibc_merge_cand;
    return true;
}

bool ff_vci_set_affine(uint64_t j, uint64_t flag)
{
    VVCLocalContext *lc = vci_lc(j);
    lc->cu->pu.inter_affine_flag = flag;
    set_cb_tab(lc, lc->fc->tab.iaf, flag);
    return true;
}

bool ff_vci_set_reference(uint64_t j, uint64_t l, uint64_t idx)
{
    vci_pu(j)->mi.ref_idx[l] = idx;
    return true;
}

bool ff_vci_amvr(uint64_t j, uint64_t affine, uint64_t mode, uint64_t enabled, uint64_t *shift)
{
    *shift = ff_vvc_amvr_shift(vci_lc(j), affine, mode, enabled);
    return true;
}

bool ff_vci_pic_weights(uint64_t j, uint64_t *v)
{
    *v = vci_lc(j)->fc->ps.pps->r->pps_wp_info_in_ph_flag;
    return true;
}

bool ff_vci_weight(uint64_t j, uint64_t picture, uint64_t l, uint64_t group, uint64_t *v)
{
    const VVCLocalContext *lc = vci_lc(j);
    const PredWeightTable *tables[2] = { &lc->sc->sh.pwt, &lc->fc->ps.ph.pwt };
    *v = tables[picture]->weight_flag[l][group][lc->cu->pu.mi.ref_idx[l]];
    return true;
}

bool ff_vci_predict(uint64_t j, uint64_t a, uint64_t b, uint64_t shift)
{
    const int flags[2] = { a, b };
    ff_vvc_mvp(vci_lc(j), flags, shift, &vci_pu(j)->mi);
    return true;
}

bool ff_vci_predict_affine(uint64_t j, uint64_t a, uint64_t b, uint64_t shift)
{
    const int flags[2] = { a, b };
    ff_vvc_affine_mvp(vci_lc(j), flags, shift, &vci_pu(j)->mi);
    return true;
}

bool ff_vci_get_mv(uint64_t j, uint64_t l, uint64_t cp, uint64_t *x, uint64_t *y)
{
    const Mv *v = &vci_pu(j)->mi.mv[l][cp];
    *x = v->x; *y = v->y;
    return true;
}

bool ff_vci_put_mv(uint64_t j, uint64_t l, uint64_t cp, uint64_t x, uint64_t y)
{
    vci_pu(j)->mi.mv[l][cp] = (Mv){ (int32_t)x, (int32_t)y };
    return true;
}

bool ff_vci_predict_ibc(uint64_t j, uint64_t flag, uint64_t shift, uint64_t *status)
{
    *status = ff_vvc_mvp_ibc(vci_lc(j), flag, shift, &vci_pu(j)->mi.mv[L0][0]);
    return true;
}

bool ff_vci_subblocks(uint64_t j, uint64_t nx, uint64_t ny)
{
    MotionInfo *mi = &vci_pu(j)->mi;
    mi->num_sb_x = nx; mi->num_sb_y = ny;
    return true;
}

bool ff_vci_store_subblocks(uint64_t j)
{
    ff_vvc_store_sb_mvs(vci_lc(j), vci_pu(j));
    return true;
}

bool ff_vci_kinds(uint64_t j, uint64_t *gpm, uint64_t *affine, uint64_t *subblock)
{
    const PredictionUnit *pu = vci_pu(j);
    *gpm = pu->merge_gpm_flag; *affine = pu->inter_affine_flag; *subblock = pu->merge_subblock_flag;
    return true;
}

bool ff_vci_refine_state(uint64_t j, uint64_t *pred, uint64_t *poc, uint64_t *ciip, uint64_t *bcw,
                         uint64_t *model, uint64_t *sym, uint64_t *mmvd, uint64_t *dmvr,
                         uint64_t *forbid_bdof, uint64_t *forbid_dmvr, uint64_t *weights)
{
    const VVCLocalContext *lc = vci_lc(j);
    const PredictionUnit *pu = &lc->cu->pu;
    const VVCPH *ph = &lc->fc->ps.ph;
    *pred = pu->mi.pred_flag; *poc = ph->poc; *ciip = lc->cu->ciip_flag; *bcw = pu->mi.bcw_idx;
    *model = pu->mi.motion_model_idc; *sym = pu->sym_mvd_flag; *mmvd = pu->mmvd_merge_flag;
    *dmvr = pu->dmvr_flag; *forbid_bdof = ph->r->ph_bdof_disabled_flag;
    *forbid_dmvr = ph->r->ph_dmvr_disabled_flag; *weights = lc->fc->ps.pps->r->pps_wp_info_in_ph_flag;
    return true;
}

bool ff_vci_ref(uint64_t j, uint64_t l, uint64_t *poc, uint64_t *lt, uint64_t *scaled)
{
    const VVCLocalContext *lc = vci_lc(j);
    const VVCRefPic *r = &lc->sc->rpl[l].refs[lc->cu->pu.mi.ref_idx[l]];
    *poc = r->poc; *lt = r->is_lt; *scaled = r->is_scaled;
    return true;
}

bool ff_vci_set_refine(uint64_t j, uint64_t dmvr, uint64_t bdof)
{
    PredictionUnit *pu = vci_pu(j);
    pu->dmvr_flag = dmvr; pu->bdof_flag = bdof;
    return true;
}

bool ff_vci_history(uint64_t j)
{
    ff_vvc_update_hmvp(vci_lc(j), &vci_pu(j)->mi);
    return true;
}

bool ff_vci_dmvr(uint64_t j, uint64_t *v)
{
    *v = vci_pu(j)->dmvr_flag;
    return true;
}

bool ff_vci_fill_intra(uint64_t j, uint64_t pred)
{
    ff_vvc_set_intra_mvf(vci_lc(j), true, pred, false);
    return true;
}

bool ff_vci_copy_grid(uint64_t j)
{
    const VVCLocalContext *lc = vci_lc(j);
    const VVCFrameContext *fc = lc->fc;
    const CodingUnit *cu = lc->cu;
    const VVCPPS *pps = fc->ps.pps;
    const size_t size = (size_t)pps->min_pu_width * pps->min_pu_height * sizeof(MvField);
    return vive_vvc_ctu_inter_copy((const uint8_t *)fc->tab.mvf, size, (uint8_t *)fc->ref->tab_dmvr_mvf, size,
                                   cu->x0, cu->y0, cu->cb_width, cu->cb_height, pps->min_pu_width);
}

static int inter_data(VVCLocalContext *lc)
{
    VCIJob job = { .lc = lc };
    uint8_t differences[2 * MAX_CONTROL_POINTS * sizeof(Mv)];
    uint64_t status;
    av_assert0(vive_vvc_ctu_inter_data((uintptr_t)&job, differences, sizeof(differences), HAVE_BIGENDIAN, &status));
    return (int32_t)status;
}
