/* SPDX-License-Identifier: LGPL-2.1-or-later */
static int pred_regular(VVCLocalContext *lc, const MvField *mv, const MvField *orig,
                        int x, int y, int w, int h, int bdof, int first)
{
    VVCBlockPrediction p;
    p.lc = lc; p.mv = mv; p.orig = orig; p.refs = p.bound;
    return vive_vvc_inter_regular((uintptr_t)&p, x, y, w, h, bdof, first, mv->pred_flag,
                                  lc->fc->ps.sps->r->sps_chroma_format_idc, lc->cu->ciip_flag,
                                  lc->sc->sh.r->sh_lmcs_used_flag) ? 0 : AVERROR_INVALIDDATA;
}
