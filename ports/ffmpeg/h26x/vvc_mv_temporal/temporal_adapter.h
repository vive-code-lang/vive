/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_mv_temporal.h"

static inline const VVCLocalContext *vmt_context(uint64_t handle)
{
    return (const VVCLocalContext *)(uintptr_t)handle;
}

bool ff_vive_vmt_picture(uint64_t job, uint64_t *poc, uint64_t *count0, uint64_t *count1, uint64_t *from_l0)
{
    const VVCLocalContext *lc = vmt_context(job);
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    *poc = lc->fc->ps.ph.poc;
    *count0 = sh->num_ref_idx_active[0]; *count1 = sh->num_ref_idx_active[1];
    *from_l0 = sh->sh_collocated_from_l0_flag;
    return true;
}

bool ff_vive_vmt_geometry(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
                          uint64_t *ctb, uint64_t *end_x, uint64_t *end_y)
{
    const VVCLocalContext *lc = vmt_context(job);
    const VVCPPS *pps = lc->fc->ps.pps;
    const int sub = lc->sc->sh.r->curr_subpic_idx;
    *x = lc->cu->x0; *y = lc->cu->y0;
    *w = lc->cu->cb_width; *h = lc->cu->cb_height;
    *ctb = lc->fc->ps.sps->ctb_log2_size_y;
    *end_x = pps->subpic_x[sub] + pps->subpic_width[sub];
    *end_y = pps->subpic_y[sub] + pps->subpic_height[sub];
    return true;
}

bool ff_vive_vmt_colocated(uint64_t job, uint64_t *present, uint64_t *table, uint64_t *poc,
                           uint64_t *enabled, uint64_t *sb_enabled, uint64_t *is_b)
{
    const VVCLocalContext *lc = vmt_context(job);
    const VVCFrame *col = lc->fc->ref->collocated_ref;
    *present = col != NULL; *table = col && col->tab_dmvr_mvf;
    *poc = col ? col->poc : 0;
    *enabled = lc->fc->ps.ph.r->ph_temporal_mvp_enabled_flag;
    *sb_enabled = lc->fc->ps.sps->r->sps_sbtmvp_enabled_flag;
    *is_b = IS_B(lc->sc->sh.r);
    return true;
}

bool ff_vive_vmt_current_ref(uint64_t job, uint64_t list, uint64_t idx, uint64_t *poc, uint64_t *longterm)
{
    const VVCRefPic *r = &vmt_context(job)->sc->rpl[list].refs[idx];
    *poc = r->poc; *longterm = r->is_lt;
    return true;
}

bool ff_vive_vmt_lookup(uint64_t job, uint64_t x, uint64_t y, uint64_t *handle, uint64_t *flags)
{
    const VVCFrameContext *fc = vmt_context(job)->fc;
    const MvField *field = fc->ref->collocated_ref->tab_dmvr_mvf +
        (y >> MIN_PU_LOG2) * fc->ps.pps->min_pu_width + (x >> MIN_PU_LOG2);
    *handle = (uintptr_t)field; *flags = field->pred_flag;
    return true;
}

bool ff_vive_vmt_motion(uint64_t handle, uint64_t list, uint64_t *x, uint64_t *y, uint64_t *index)
{
    const MvField *f = (const MvField *)(uintptr_t)handle;
    *x = f->mv[list].x; *y = f->mv[list].y; *index = f->ref_idx[list];
    return true;
}

bool ff_vive_vmt_reference(uint64_t job, uint64_t x, uint64_t y, uint64_t list, uint64_t idx,
                           uint64_t *poc, uint64_t *longterm)
{
    const VVCFrameContext *fc = vmt_context(job)->fc;
    const RefPicList *lists = ff_vvc_get_ref_list(fc, fc->ref->collocated_ref, x, y);
    *poc = lists[list].refs[idx].poc; *longterm = lists[list].refs[idx].is_lt;
    return true;
}

void ff_vvc_mv_scale(Mv *dst, const Mv *src, int td, int tb)
{
    uint64_t x, y;
    av_assert0(vive_vvc_mv_scale(src->x, src->y, td, tb, &x, &y));
    *dst = (Mv){ (int32_t)x, (int32_t)y };
}

void ff_vvc_round_mv(Mv *mv, const int left, const int right)
{
    uint64_t x, y;
    av_assert0(vive_vvc_mv_round(mv->x, mv->y, left, right, &x, &y));
    *mv = (Mv){ (int32_t)x, (int32_t)y };
}

void ff_vvc_clip_mv(Mv *mv)
{
    uint64_t x, y;
    av_assert0(vive_vvc_mv_clip(mv->x, mv->y, &x, &y));
    *mv = (Mv){ (int32_t)x, (int32_t)y };
}

int ff_vvc_no_backward_pred_flag(const VVCLocalContext *lc)
{
    uint64_t value;
    av_assert0(vive_vvc_mv_no_backward((uintptr_t)lc, &value));
    return value;
}

static int temporal_luma_motion_vector(const VVCLocalContext *lc, const int idx, Mv *mv,
                                      const int list, int center, int sub)
{
    uint64_t effect, x, y;
    av_assert0(vive_vvc_mv_temporal((uintptr_t)lc, idx, list, center, sub, &effect, &x, &y));
    if (effect)
        *mv = (Mv){ (int32_t)x, (int32_t)y };
    return effect == 2;
}
