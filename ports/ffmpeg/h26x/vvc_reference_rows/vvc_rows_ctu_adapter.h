/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_reference_rows.h>

bool ff_vcrw_ctu(uint64_t h, uint64_t rs, uint64_t *ctu, uint64_t *first, uint64_t *intra,
                 uint64_t *l0, uint64_t *l1)
{
    const VVCLocalContext *lc = (const void *)(uintptr_t)h;
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    *ctu = (uintptr_t)&lc->fc->tab.ctus[rs];
    *first = (uintptr_t)lc->fc->tab.cus[rs];
    *intra = IS_I(sh);
    *l0 = sh->num_ref_idx_active[0];
    *l1 = sh->num_ref_idx_active[1];
    return true;
}
bool ff_vcrw_clear_dmvr(uint64_t h)
{
    ((CTU *)(uintptr_t)h)->has_dmvr = 0;
    return true;
}
bool ff_vcrw_clear_rows(uint64_t h, uint64_t side, uint64_t n)
{
    CTU *ctu = (void *)(uintptr_t)h;
    memset(ctu->max_y[side], -1, sizeof(ctu->max_y[side][0]) * n);
    return true;
}
bool ff_vcrw_dmvr(uint64_t h, uint64_t flag)
{
    ((CTU *)(uintptr_t)h)->has_dmvr = flag;
    return true;
}
bool ff_vcrw_complete(uint64_t h)
{
    CTU *ctu = (void *)(uintptr_t)h;
    ctu->max_y_idx[0] = ctu->max_y_idx[1] = 0;
    return true;
}
bool ff_vcrw_description(uint64_t h, uint64_t *intra, uint64_t *palette, uint64_t *chroma, uint64_t *next)
{
    const CodingUnit *cu = (const void *)(uintptr_t)h;
    *intra = cu->pred_mode == MODE_INTRA;
    *palette = cu->pred_mode == MODE_PLT;
    *chroma = cu->tree_type == DUAL_TREE_CHROMA;
    *next = (uintptr_t)cu->next;
    return true;
}
bool ff_vcrw_motion_kind(uint64_t h, uint64_t *gpm, uint64_t *affine, uint64_t *dmvr)
{
    const PredictionUnit *p = &((const CodingUnit *)(uintptr_t)h)->pu;
    *gpm = p->merge_gpm_flag;
    *affine = p->inter_affine_flag;
    *dmvr = p->dmvr_flag;
    return true;
}
bool ff_vcrw_region(uint64_t h, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *v)
{
    const CodingUnit *cu = (const void *)(uintptr_t)h;
    *x = cu->x0;
    *y = cu->y0;
    *w = cu->cb_width;
    *v = cu->cb_height;
    return true;
}
bool ff_vcrw_partitions(uint64_t h, uint64_t *cols, uint64_t *rows)
{
    const MotionInfo *mi = &((const CodingUnit *)(uintptr_t)h)->pu.mi;
    *cols = mi->num_sb_x;
    *rows = mi->num_sb_y;
    return true;
}
bool ff_vcrw_wedge(uint64_t h, uint64_t i, uint64_t *out, uint64_t *selection)
{
    const MvField *mv = &((const CodingUnit *)(uintptr_t)h)->pu.gpm_mv[i];
    *out = (uintptr_t)mv;
    *selection = mv->pred_flag;
    return true;
}
bool ff_vcrw_motion(uint64_t h, uint64_t x, uint64_t y, uint64_t *out, uint64_t *selection)
{
    const VVCLocalContext *lc = (const void *)(uintptr_t)h;
    const MvField *mv = ff_vvc_get_mvf(lc->fc, x, y);
    *out = (uintptr_t)mv;
    *selection = mv->pred_flag;
    return true;
}
bool ff_vcrw_vector(uint64_t h, uint64_t side, uint64_t *index, uint64_t *dy)
{
    const MvField *m = (const void *)(uintptr_t)h;
    *index = m->ref_idx[side];
    *dy = (int64_t)m->mv[side].y;
    return true;
}
bool ff_vcrw_ref(uint64_t h, uint64_t side, uint64_t index, uint64_t *handle, uint64_t *scaled)
{
    const VVCLocalContext *lc = (const void *)(uintptr_t)h;
    const VVCRefPic *r = &lc->sc->rpl[side].refs[index];
    *handle = (uintptr_t)r;
    *scaled = r->ref && r->is_scaled;
    return true;
}
bool ff_vcrw_picture(uint64_t h, uint64_t *top, uint64_t *span)
{
    const VVCLocalContext *lc = (const void *)(uintptr_t)h;
    unsigned i = lc->sc->sh.r->curr_subpic_idx;
    *top = lc->fc->ps.pps->subpic_y[i];
    *span = lc->fc->ps.pps->subpic_height[i];
    return true;
}
bool ff_vcrw_scaling(uint64_t h, uint64_t r, uint64_t *scale, uint64_t *current, uint64_t *reference,
                     uint64_t *shift, uint64_t *ref_shift, uint64_t *chroma, uint64_t *collocated,
                     uint64_t *top, uint64_t *span)
{
    const VVCLocalContext *lc = (const void *)(uintptr_t)h;
    const VVCSPS *sps = lc->fc->ps.sps;
    const VVCRefPic *entry = (const void *)(uintptr_t)r;
    const VVCFrame *ref = entry->ref;
    unsigned i = lc->sc->sh.r->curr_subpic_idx;
    *scale = entry->scale[1];
    *current = (int64_t)lc->fc->ref->scaling_win.top_offset;
    *reference = (int64_t)ref->scaling_win.top_offset;
    *shift = sps->vshift[CHROMA];
    *ref_shift = ref->sps->vshift[CHROMA];
    *chroma = !!sps->r->sps_chroma_format_idc;
    *collocated = sps->r->sps_chroma_vertical_collocated_flag;
    *top = ref->pps->subpic_y[i];
    *span = ref->pps->subpic_height[i];
    return true;
}
bool ff_vcrw_prior(uint64_t h, uint64_t side, uint64_t i, uint64_t *row)
{
    *row = (int64_t)((const CTU *)(uintptr_t)h)->max_y[side][i];
    return true;
}
bool ff_vcrw_record(uint64_t h, uint64_t side, uint64_t i, uint64_t row)
{
    ((CTU *)(uintptr_t)h)->max_y[side][i] = row;
    return true;
}
