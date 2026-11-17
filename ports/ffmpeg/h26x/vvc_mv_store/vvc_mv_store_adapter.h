/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_mv_store.h"
#include "vive_vvc_motion_field_layout.h"

/* The FFmpeg frame tables and placed prediction scratch stay in their native
 * storage. Coordinates, candidate selection and all per-cell writes are checked. */
#define VMS_TABLE(fc, ptr) (uint8_t *)(ptr), ((size_t)(fc)->ps.pps->min_pu_width * (fc)->ps.pps->min_pu_height * sizeof(MvField))
#define VMS_OBJECT(v) ((uint8_t *)&(v)), sizeof(v)
#define VMS_READ(v) ((const uint8_t *)&(v)), sizeof(v)

bool ff_vive_vms_scaled(uint64_t context, uint64_t list, uint64_t idx, uint64_t *scaled)
{
    const VVCLocalContext *lc = (const VVCLocalContext *)(uintptr_t)context;
    *scaled = lc->sc->rpl[list].refs[idx].is_scaled;
    return true;
}

void ff_vvc_set_mvf(const VVCLocalContext *lc, int x, int y, int w, int h, const MvField *src)
{
    /* A decoder may use an existing grid entry as the fill value. */
    uint8_t field[sizeof(*src)];
    memcpy(field, src, sizeof(field));
    av_assert0(vive_vvc_mvf_fill(VMS_TABLE(lc->fc, lc->fc->tab.mvf), field, sizeof(field),
                                 x, y, w, h, lc->fc->ps.pps->min_pu_width, HAVE_BIGENDIAN));
}

void ff_vvc_set_intra_mvf(const VVCLocalContext *lc, bool dmvr, PredFlag flags, bool ciip)
{
    const VVCFrameContext *fc = lc->fc;
    const CodingUnit *cu = lc->cu;
    MvField *dst = dmvr ? fc->ref->tab_dmvr_mvf : fc->tab.mvf;
    av_assert0(vive_vvc_mvf_intra(VMS_TABLE(fc, dst), cu->x0, cu->y0, cu->cb_width, cu->cb_height,
                                  fc->ps.pps->min_pu_width, flags, ciip));
}

void ff_vvc_store_sb_mvs(const VVCLocalContext *lc, PredictionUnit *pu)
{
    const VVCFrameContext *fc = lc->fc;
    const CodingUnit *cu = lc->cu;
    const MotionInfo *mi = &pu->mi;
    size_t cp_bytes = (size_t)fc->ps.pps->min_cb_width * fc->ps.pps->min_cb_height *
                      MAX_CONTROL_POINTS * sizeof(Mv);
    av_assert0(vive_vvc_mvf_affine(VMS_TABLE(fc, fc->tab.mvf),
        (uint8_t *)fc->tab.cp_mv[0], cp_bytes, (uint8_t *)fc->tab.cp_mv[1], cp_bytes,
        VMS_OBJECT(pu->diff_mv_x), VMS_OBJECT(pu->diff_mv_y), VMS_OBJECT(pu->cb_prof_flag),
        VMS_READ(mi->mv), VMS_READ(mi->ref_idx), (uintptr_t)lc,
        cu->x0, cu->y0, cu->cb_width, cu->cb_height, fc->ps.pps->min_pu_width, fc->ps.pps->min_cb_width,
        fc->ps.sps->min_cb_log2_size_y, mi->motion_model_idc, mi->pred_flag, mi->hpel_if_idx, mi->bcw_idx,
        mi->num_sb_x, mi->num_sb_y, fc->ps.ph.r->ph_prof_disabled_flag, HAVE_BIGENDIAN));
}

void ff_vvc_store_gpm_mvf(const VVCLocalContext *lc, const PredictionUnit *pu)
{
    const VVCFrameContext *fc = lc->fc;
    const CodingUnit *cu = lc->cu;
    av_assert0(vive_vvc_mvf_gpm(VMS_TABLE(fc, fc->tab.mvf), VMS_READ(pu->gpm_mv), cu->x0, cu->y0,
                                cu->cb_width, cu->cb_height, fc->ps.pps->min_pu_width,
                                pu->gpm_partition_idx, HAVE_BIGENDIAN));
}

void ff_vvc_store_mvf(const VVCLocalContext *lc, const MvField *mvf)
{
    const CodingUnit *cu = lc->cu;
    ff_vvc_set_mvf(lc, cu->x0, cu->y0, cu->cb_width, cu->cb_height, mvf);
}

void ff_vvc_store_mv(const VVCLocalContext *lc, const MotionInfo *mi)
{
    const CodingUnit *cu = lc->cu;
    const VVCFrameContext *fc = lc->fc;
    av_assert0(vive_vvc_mvf_store(VMS_TABLE(fc, fc->tab.mvf), VMS_READ(mi->mv), VMS_READ(mi->ref_idx),
        cu->x0, cu->y0, cu->cb_width, cu->cb_height, fc->ps.pps->min_pu_width,
        mi->pred_flag, mi->hpel_if_idx, mi->bcw_idx, HAVE_BIGENDIAN));
}
#undef VMS_TABLE
#undef VMS_OBJECT
#undef VMS_READ
