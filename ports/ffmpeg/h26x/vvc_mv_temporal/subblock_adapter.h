/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_vmt_neighbour(uint64_t handle, uint64_t *field, uint64_t *flags)
{
    const NeighbourIdx a1 = A1;
    const MvField *f = derive_corner_mvf((NeighbourContext *)(uintptr_t)handle, &a1, 1);
    *field = (uintptr_t)f; *flags = f ? f->pred_flag : 0;
    return true;
}

bool ff_vive_vmt_grid(uint64_t handle, uint64_t nx, uint64_t ny)
{
    PredictionUnit *pu = (PredictionUnit *)(uintptr_t)handle;
    pu->mi.num_sb_x = nx; pu->mi.num_sb_y = ny;
    return true;
}

bool ff_vive_vmt_store(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                       uint64_t flags, uint64_t ax, uint64_t ay, uint64_t bx, uint64_t by)
{
    MvField f = { .mv = { { (int32_t)ax, (int32_t)ay }, { (int32_t)bx, (int32_t)by } }, .pred_flag = flags };
    ff_vvc_set_mvf(vmt_context(job), x, y, w, h, &f);
    return true;
}

static int sb_temporal_merge_candidate(const VVCLocalContext *lc, NeighbourContext *ctx, PredictionUnit *pu)
{
    uint64_t available;
    av_assert0(vive_vvc_mv_subblocks((uintptr_t)lc, (uintptr_t)ctx, (uintptr_t)pu, &available));
    return available;
}
