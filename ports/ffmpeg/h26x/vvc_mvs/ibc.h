/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int vvc_ibc_vector(VVCLocalContext *lc, int index, int shift, int add_delta, int dx, int dy, Mv *mv)
{
    const VVCFrameContext *fc = lc->fc;
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const CodingUnit *cu = lc->cu;
    const EntryPoint *ep = lc->ep;
    uint64_t px, py, crosses;
    ff_vvc_set_neighbour_available(lc, cu->x0, cu->y0, cu->cb_width, cu->cb_height);
    av_assert0(vive_vvc_ibc_predict(fc->tab.cb_width[0], vvc_mv_block_bytes(pps),
                    (const uint8_t *)fc->tab.mvf, vvc_mv_grid_bytes(pps),
                    (const uint8_t *)ep->hmvp_ibc, ep->num_hmvp_ibc * sizeof(MvField),
                    cu->x0, cu->y0, cu->cb_width, cu->cb_height, sps->ctb_log2_size_y,
                    sps->r->sps_entropy_coding_sync_enabled_flag, sps->min_cb_log2_size_y,
                    pps->min_cb_width, MIN_PU_LOG2, pps->min_pu_width, lc->na.cand_left, lc->na.cand_up,
                    index, add_delta, dx, dy, shift, HAVE_BIGENDIAN, &px, &py));
    mv->x = (int32_t)px;
    mv->y = (int32_t)py;
    av_assert0(vive_vvc_ibc_crosses_ctb(sps->ctb_size_y, cu->y0, cu->cb_height, cu->pu.mi.mv[L0][0].y, &crosses));
    if (crosses) {
        av_log(fc->log_ctx, AV_LOG_ERROR, "IBC region spans multiple CTBs.\n");
        return AVERROR_INVALIDDATA;
    }
    return 0;
}
int ff_vvc_mvp_ibc(VVCLocalContext *lc, const int index, const int shift, Mv *mv)
{
    return vvc_ibc_vector(lc, index, shift, 1, mv->x, mv->y, mv);
}
int ff_vvc_luma_mv_merge_ibc(VVCLocalContext *lc, const int index, Mv *mv)
{
    return vvc_ibc_vector(lc, index, 0, 0, 0, 0, mv);
}
