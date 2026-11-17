/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void FUNC(prepare_prediction)(VVCIntraPrediction *p, int x, int y, int w, int h,
                                     int c, int mip, int mode, int ref, int pdpc)
{
    FUNC(prepare_intra_edge_params)(p->lc, &p->edge, (const pixel *)p->dst, p->stride, x, y, w, h,
                                    c, mip, mode, ref, pdpc);
}

static void FUNC(intra_pred)(const VVCLocalContext *lc, int x, int y, int w, int h, int c)
{
    const VVCSPS *sps = lc->fc->ps.sps;
    const CodingUnit *cu = lc->cu;
    VVCIntraPrediction p;
    p.lc = lc;
    p.depth = BIT_DEPTH;
    p.unit = sizeof(pixel);
    p.prepare = FUNC(prepare_prediction);
    av_assert0(vive_vvc_intra_predict((uintptr_t)&p, x, y, w, h, c, sps->min_cb_log2_size_y,
        sps->hshift[c], sps->vshift[c], cu->cb_width, cu->cb_height, cu->isp_split_type,
        cu->intra_pred_mode_y, cu->intra_pred_mode_c, cu->mip_chroma_direct_flag,
        cu->intra_luma_ref_idx, cu->bdpcm_flag[c]));
}
