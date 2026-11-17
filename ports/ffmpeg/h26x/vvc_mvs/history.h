/* SPDX-License-Identifier: LGPL-2.1-or-later */
void ff_vvc_update_hmvp(VVCLocalContext *lc, const MotionInfo *mi)
{
    const VVCFrameContext *fc = lc->fc;
    const VVCPPS *pps = fc->ps.pps;
    const CodingUnit *cu = lc->cu;
    const int ibc = cu->pred_mode == MODE_IBC;
    EntryPoint *ep = lc->ep;
    MvField *table = ibc ? ep->hmvp_ibc : ep->hmvp;
    int *count = ibc ? &ep->num_hmvp_ibc : &ep->num_hmvp;
    uint64_t updated, removed, source;
    av_assert0(vive_vvc_hmvp_update((const uint8_t *)table, sizeof(ep->hmvp),
                    (const uint8_t *)fc->tab.mvf, vvc_mv_grid_bytes(pps), *count, FF_ARRAY_ELEMS(ep->hmvp),
                    ibc, cu->x0, cu->y0, cu->cb_width, cu->cb_height, fc->ps.sps->log2_parallel_merge_level,
                    MIN_PU_LOG2, pps->min_pu_width, &updated, &removed, &source));
    if (updated) {
        const size_t last = updated - 1;
        memmove(table + removed, table + removed + 1, (last - removed) * sizeof(*table));
        table[last] = fc->tab.mvf[source];
        *count = updated;
    }
}
MvField *ff_vvc_get_mvf(const VVCFrameContext *fc, const int x, const int y)
{
    uint64_t index;
    av_assert0(vive_vvc_mv_index(x, y, MIN_PU_LOG2, fc->ps.pps->min_pu_width, &index));
    return fc->tab.mvf + (ptrdiff_t)index;
}
