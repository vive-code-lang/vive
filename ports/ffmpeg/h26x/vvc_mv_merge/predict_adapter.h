/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_vmm_affine(uint64_t handle, uint64_t x, uint64_t y, uint64_t list,
                        uint64_t ref0, uint64_t ref1, uint64_t count, uint64_t at,
                        uint8_t *dest, size_t size, uint64_t *found)
{
    const NeighbourContext *ctx = (const NeighbourContext *)(uintptr_t)handle;
    const int8_t refs[2] = { ref0, ref1 };
    *found = affine_mvp_candidate(ctx->lc, x, y, list, refs, (Mv *)(dest + at), count);
    return true;
}

static int mvp_from_nbs(NeighbourContext *ctx, const NeighbourIdx *ids, const int n, const int lx,
                        const int8_t *ref_idx, const int shift, Mv *cps, const int count)
{
    const VVCFrameContext *fc = ctx->lc->fc;
    uint64_t found;
    av_assert0(vive_vvc_mvp_from_neighbours((uintptr_t)ctx, (const uint8_t *)fc->tab.mvf, vmm_grid_size(fc),
               (uint8_t *)cps, count * sizeof(Mv), (uintptr_t)ids, n, lx, ref_idx[lx], ref_idx[lx],
               count, shift, fc->ps.pps->min_pu_width, HAVE_BIGENDIAN, &found));
    return found;
}

#define AFFINE_MVP_FROM_NBS(nbs) \
    mvp_from_nbs(&nctx, nbs, FF_ARRAY_ELEMS(nbs), lx, ref_idx, amvr_shift, cps, num_cp)

void ff_vvc_mvp(VVCLocalContext *lc, const int *flags, const int shift, MotionInfo *mi)
{
    const VVCFrameContext *fc = lc->fc;
    uint64_t subblocks;
    NeighbourContext ctx;
    vmm_begin(&ctx, lc);
    av_assert0(vive_vvc_mv_mvp((uintptr_t)&ctx, (const uint8_t *)fc->tab.mvf, vmm_grid_size(fc),
               (const uint8_t *)lc->ep->hmvp, lc->ep->num_hmvp * sizeof(MvField),
               (const uint8_t *)flags, 2 * sizeof(*flags), (const uint8_t *)mi->ref_idx, sizeof(mi->ref_idx),
               (uint8_t *)mi->mv, sizeof(mi->mv), fc->ps.pps->min_pu_width, mi->pred_flag, shift,
               HAVE_BIGENDIAN, &subblocks));
    mi->num_sb_x = mi->num_sb_y = subblocks;
}
