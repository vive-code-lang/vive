/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_mv_affine.h>

typedef struct VVCAffineWork {
    VVCLocalContext *lc;
    NeighbourContext *neighbours;
    PredictionUnit *pu;
    MotionInfo *mi;
    const int *targets;
    MvField corner;
} VVCAffineWork;

static av_always_inline VVCAffineWork *affine_work(uint64_t handle)
{
    return (VVCAffineWork *)(uintptr_t)handle;
}

static av_always_inline uint64_t affine_vector_word(Mv value)
{
    return (uint32_t)value.x | ((uint64_t)(uint32_t)value.y << 32);
}

static av_always_inline Mv affine_mv(uint64_t word)
{
    return (Mv){ (int32_t)word, (int32_t)(word >> 32) };
}

bool ff_vive_aff_geometry(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w,
                          uint64_t *h, uint64_t *ctb, uint64_t *shift, uint64_t *cb_pitch, uint64_t *pu_pitch)
{
    const VVCLocalContext *lc = affine_work(job)->lc;
    *x = lc->cu->x0; *y = lc->cu->y0;
    *w = lc->cu->cb_width; *h = lc->cu->cb_height;
    *ctb = lc->fc->ps.sps->ctb_size_y; *shift = lc->fc->ps.sps->min_cb_log2_size_y;
    *cb_pitch = lc->fc->ps.pps->min_cb_width; *pu_pitch = lc->fc->ps.pps->min_pu_width;
    return true;
}

bool ff_vive_aff_model(uint64_t job, uint64_t cell, uint64_t *model)
{
    *model = affine_work(job)->lc->fc->tab.mmi[cell];
    return true;
}

bool ff_vive_aff_rectangle(uint64_t job, uint64_t cell, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h)
{
    const VVCFrameContext *fc = affine_work(job)->lc->fc;
    *x = fc->tab.cb_pos_x[0][cell]; *y = fc->tab.cb_pos_y[0][cell];
    *w = fc->tab.cb_width[0][cell]; *h = fc->tab.cb_height[0][cell];
    return true;
}

bool ff_vive_aff_field(uint64_t job, uint64_t cell, uint64_t *field)
{
    *field = (uintptr_t)(affine_work(job)->lc->fc->tab.mvf + cell);
    return true;
}

bool ff_vive_aff_header(uint64_t handle, uint64_t *flags, uint64_t *ref0, uint64_t *ref1, uint64_t *weight)
{
    const MvField *f = (const MvField *)(uintptr_t)handle;
    *flags = f->pred_flag; *ref0 = f->ref_idx[0]; *ref1 = f->ref_idx[1]; *weight = f->bcw_idx;
    return true;
}

bool ff_vive_aff_vector(uint64_t handle, uint64_t list, uint64_t *vector)
{
    *vector = affine_vector_word(((const MvField *)(uintptr_t)handle)->mv[list]);
    return true;
}

bool ff_vive_aff_control(uint64_t job, uint64_t list, uint64_t cell, uint64_t corner, uint64_t *vector)
{
    const VVCFrameContext *fc = affine_work(job)->lc->fc;
    *vector = affine_vector_word(fc->tab.cp_mv[list][cell * MAX_CONTROL_POINTS + corner]);
    return true;
}

bool ff_vive_aff_poc(uint64_t job, uint64_t list, uint64_t reference, uint64_t *poc)
{
    *poc = affine_work(job)->lc->sc->rpl[list].refs[(int)reference].poc;
    return true;
}

bool ff_vive_aff_step(uint64_t job, uint64_t index, uint64_t merge, uint64_t *avail, uint64_t *x, uint64_t *y)
{
    VVCAffineWork *s = affine_work(job);
    Neighbour *n = &s->neighbours->neighbours[index];
    *avail = check_available(n, s->lc, merge);
    *x = n->x; *y = n->y;
    return true;
}

bool ff_vive_aff_order(uint64_t ids, uint64_t i, uint64_t *id)
{
    *id = ((const NeighbourIdx *)(uintptr_t)ids)[i];
    return true;
}

bool ff_vive_aff_put(uint64_t dest, uint64_t i, uint64_t vector)
{
    ((Mv *)(uintptr_t)dest)[i] = affine_mv(vector);
    return true;
}

bool ff_vive_aff_get(uint64_t dest, uint64_t i, uint64_t *vector)
{
    *vector = affine_vector_word(((const Mv *)(uintptr_t)dest)[i]);
    return true;
}

bool ff_vive_aff_dest(uint64_t job, uint64_t list, uint64_t *dest)
{
    *dest = (uintptr_t)affine_work(job)->mi->mv[list];
    return true;
}

bool ff_vive_aff_set_ref(uint64_t job, uint64_t list, uint64_t reference)
{
    affine_work(job)->mi->ref_idx[list] = reference;
    return true;
}

bool ff_vive_aff_set_model(uint64_t job, uint64_t model)
{
    affine_work(job)->mi->motion_model_idc = model;
    return true;
}

bool ff_vive_aff_set_weight(uint64_t job, uint64_t weight)
{
    affine_work(job)->mi->bcw_idx = weight;
    return true;
}

bool ff_vive_aff_set_flags(uint64_t job, uint64_t flags)
{
    affine_work(job)->mi->pred_flag = flags;
    return true;
}

bool ff_vive_aff_neighbours(uint64_t job)
{
    VVCLocalContext *lc = affine_work(job)->lc;
    const CodingUnit *cu = lc->cu;
    ff_vvc_set_neighbour_available(lc, cu->x0, cu->y0, cu->cb_width, cu->cb_height);
    return true;
}

bool ff_vive_aff_begin(uint64_t job)
{
    VVCAffineWork *s = affine_work(job);
    init_neighbour_context(s->neighbours, s->lc);
    return true;
}

bool ff_vive_aff_settings(uint64_t job, uint64_t *affine, uint64_t *six, uint64_t *temporal, uint64_t *b)
{
    const VVCLocalContext *lc = affine_work(job)->lc;
    *affine = lc->fc->ps.sps->r->sps_affine_enabled_flag;
    *six = lc->fc->ps.sps->r->sps_6param_affine_enabled_flag;
    *temporal = lc->fc->ps.ph.r->ph_temporal_mvp_enabled_flag;
    *b = IS_B(lc->sc->sh.r);
    return true;
}

bool ff_vive_aff_bind_grid(uint64_t job, uint64_t x, uint64_t y)
{
    MotionInfo *mi = affine_work(job)->mi;
    mi->num_sb_x = x; mi->num_sb_y = y;
    return true;
}

bool ff_vive_aff_mark_affine(uint64_t job)
{
    affine_work(job)->pu->inter_affine_flag = 1;
    return true;
}

bool ff_vive_aff_temporal(uint64_t job, uint64_t list, uint64_t ref, uint64_t mvp, uint64_t *found, uint64_t *vector)
{
    Mv mv = { 0, 0 };
    *found = temporal_luma_motion_vector(affine_work(job)->lc, ref, &mv, list, mvp, 0);
    *vector = affine_vector_word(mv);
    return true;
}

bool ff_vive_aff_temp_field(uint64_t job, uint64_t mask, uint64_t a, uint64_t b, uint64_t *field)
{
    MvField *f = &affine_work(job)->corner;
    *f = (MvField){ .mv = { affine_mv(a), affine_mv(b) }, .pred_flag = mask };
    *field = (uintptr_t)f;
    return true;
}

bool ff_vive_aff_target(uint64_t job, uint64_t list, uint64_t *target)
{
    *target = affine_work(job)->targets[list];
    return true;
}

bool ff_vive_aff_read_info(uint64_t job, uint64_t *flags, uint64_t *model, uint64_t *r0, uint64_t *r1)
{
    const MotionInfo *mi = affine_work(job)->mi;
    *flags = mi->pred_flag; *model = mi->motion_model_idc;
    *r0 = mi->ref_idx[0]; *r1 = mi->ref_idx[1];
    return true;
}

bool ff_vive_aff_reset(uint64_t job)
{
    MotionInfo *mi = affine_work(job)->mi;
    memset(mi, 0, sizeof(*mi));
    return true;
}

static int sb_temporal_merge_candidate(const VVCLocalContext *, NeighbourContext *, PredictionUnit *);

bool ff_vive_aff_temporal_subblock(uint64_t job, uint64_t *found)
{
    VVCAffineWork *s = affine_work(job);
    *found = sb_temporal_merge_candidate(s->lc, s->neighbours, s->pu);
    return true;
}

bool ff_vive_aff_finish_subblocks(uint64_t job)
{
    VVCAffineWork *s = affine_work(job);
    ff_vvc_store_sb_mvs(s->lc, s->pu);
    return true;
}

static const MvField *derive_corner_mvf(NeighbourContext *ctx, const NeighbourIdx *order, const int count)
{
    VVCAffineWork work = { .lc = (VVCLocalContext *)ctx->lc, .neighbours = ctx };
    uint64_t field;
    av_assert0(vive_vvc_affine_corner((uintptr_t)&work, (uintptr_t)order, count, &field));
    return (const MvField *)(uintptr_t)field;
}

static int affine_mvp_candidate(const VVCLocalContext *lc, const int x, const int y, const int list,
                                const int8_t *ref_idx, Mv *cps, const int count)
{
    VVCAffineWork work = { .lc = (VVCLocalContext *)lc };
    uint64_t available;
    av_assert0(vive_vvc_affine_from_neighbour((uintptr_t)&work, x, y, list, ref_idx[list], count,
                                               (uintptr_t)cps, &available));
    return available;
}

void ff_vvc_sb_mv_merge_mode(VVCLocalContext *lc, const int idx, PredictionUnit *pu)
{
    NeighbourContext nctx;
    VVCAffineWork work = { .lc = lc, .neighbours = &nctx, .pu = pu, .mi = &pu->mi };
    av_assert0(vive_vvc_affine_subblock((uintptr_t)&work, idx));
}

void ff_vvc_affine_mvp(VVCLocalContext *lc, const int *targets, const int shift, MotionInfo *mi)
{
    NeighbourContext nctx;
    VVCAffineWork work = { .lc = lc, .neighbours = &nctx, .mi = mi, .targets = targets };
    av_assert0(vive_vvc_affine_mvp((uintptr_t)&work, shift));
}
