/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_mv_merge.h>
#include <vvc_mv_field.h>

static size_t vmm_grid_size(const VVCFrameContext *fc)
{
    return (size_t)fc->ps.pps->min_pu_width * fc->ps.pps->min_pu_height * sizeof(MvField);
}

static void vmm_begin(NeighbourContext *ctx, VVCLocalContext *lc)
{
    const CodingUnit *cu = lc->cu;
    ff_vvc_set_neighbour_available(lc, cu->x0, cu->y0, cu->cb_width, cu->cb_height);
    init_neighbour_context(ctx, lc);
}

bool ff_vive_vmm_neighbour(uint64_t handle, uint64_t id, uint64_t mer,
                           uint64_t *available, uint64_t *x, uint64_t *y)
{
    NeighbourContext *ctx = (NeighbourContext *)(uintptr_t)handle;
    Neighbour *n = &ctx->neighbours[id];
    *available = check_available(n, ctx->lc, mer);
    *x = n->x;
    *y = n->y;
    return true;
}

bool ff_vive_vmm_temporal(uint64_t handle, uint64_t list, uint64_t ref,
                          uint64_t *available, uint64_t *x, uint64_t *y)
{
    const NeighbourContext *ctx = (const NeighbourContext *)(uintptr_t)handle;
    Mv mv = { 0 };
    *available = temporal_luma_motion_vector(ctx->lc, (int8_t)ref, &mv, list, 1, 0);
    *x = mv.x;
    *y = mv.y;
    return true;
}

bool ff_vive_vmm_poc(uint64_t handle, uint64_t list, uint64_t ref, uint64_t *poc)
{
    const NeighbourContext *ctx = (const NeighbourContext *)(uintptr_t)handle;
    *poc = ctx->lc->sc->rpl[list].refs[(int8_t)ref].poc;
    return true;
}

bool ff_vive_vmm_id(uint64_t handle, uint64_t i, uint64_t *id)
{
    *id = ((const NeighbourIdx *)(uintptr_t)handle)[i];
    return true;
}

static void vmm_merge(VVCLocalContext *lc, int geometric, int index0, int index1, int ciip,
                      MvField *out, size_t count)
{
    const H266RawSliceHeader *sh = lc->sc->sh.r;
    const VVCFrameContext *fc = lc->fc;
    uint64_t lists, refs, temporal;
    NeighbourContext ctx;
    MvField candidates[MRG_MAX_NUM_CANDS] = { 0 };
    vmm_begin(&ctx, lc);
    av_assert0(vive_vvc_mv_merge_parameters(lc->cu->cb_width, lc->cu->cb_height,
               fc->ps.ph.r->ph_temporal_mvp_enabled_flag, IS_B(sh), IS_P(sh),
               sh->num_ref_idx_active[0], sh->num_ref_idx_active[1], &lists, &refs, &temporal));
    av_assert0(vive_vvc_mv_merge((uintptr_t)&ctx, (const uint8_t *)fc->tab.mvf, vmm_grid_size(fc),
               (const uint8_t *)lc->ep->hmvp, lc->ep->num_hmvp * sizeof(MvField),
               (uint8_t *)candidates, sizeof(candidates), (uint8_t *)out, count * sizeof(*out),
               fc->ps.pps->min_pu_width, fc->ps.sps->max_num_merge_cand, lists, refs,
               temporal, geometric, index0, index1, ciip, HAVE_BIGENDIAN));
}

void ff_vvc_luma_mv_merge_mode(VVCLocalContext *lc, const int merge_idx, const int ciip_flag, MvField *mv)
{
    vmm_merge(lc, 0, merge_idx, 0, ciip_flag, mv, 1);
}

void ff_vvc_luma_mv_merge_gpm(VVCLocalContext *lc, const int indices[2], MvField *mv)
{
    vmm_merge(lc, 1, indices[0], indices[1], 0, mv, 2);
}
