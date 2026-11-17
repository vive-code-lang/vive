/* SPDX-License-Identifier: LGPL-2.1-or-later */
_Static_assert(NUM_NBS == 7 && sizeof(Neighbour) == 16 && offsetof(Neighbour, x) == 0 &&
               offsetof(Neighbour, y) == 4 && offsetof(Neighbour, checked) == 8 &&
               offsetof(Neighbour, available) == 12, "VVC spatial neighbour layout");

static void init_neighbour_context(NeighbourContext *ctx, const VVCLocalContext *lc)
{
    const VVCFrameContext *fc = lc->fc;
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const CodingUnit *cu = lc->cu;
    const NeighbourAvailable *na = &lc->na;
    ctx->lc = lc;
    av_assert0(vive_vvc_mv_neighbours((uint8_t *)ctx->neighbours, sizeof(ctx->neighbours),
                    fc->tab.cb_width[0], vvc_mv_block_bytes(pps), cu->x0, cu->y0, cu->cb_width, cu->cb_height,
                    sps->ctb_log2_size_y, lc->ctb_left_flag, pps->height, sps->min_cb_log2_size_y,
                    pps->min_cb_width, na->cand_left, na->cand_up, na->cand_up_right, na->cand_up_left, HAVE_BIGENDIAN));
}
static int check_available(Neighbour *n, const VVCLocalContext *lc, const int check_mer)
{
    const VVCFrameContext *fc = lc->fc;
    const VVCSPS *sps = fc->ps.sps;
    const VVCPPS *pps = fc->ps.pps;
    const CodingUnit *cu = lc->cu;
    uint64_t found;
    av_assert0(vive_vvc_mv_check_neighbour((uint8_t *)n, sizeof(*n), fc->tab.cb_width[0], vvc_mv_block_bytes(pps),
                    (const uint8_t *)fc->tab.mvf, vvc_mv_grid_bytes(pps), cu->x0, cu->y0, cu->pred_mode,
                    sps->ctb_log2_size_y, sps->r->sps_entropy_coding_sync_enabled_flag, sps->min_cb_log2_size_y,
                    pps->min_cb_width, MIN_PU_LOG2, pps->min_pu_width, sps->log2_parallel_merge_level,
                    check_mer, HAVE_BIGENDIAN, &found));
    return found;
}
