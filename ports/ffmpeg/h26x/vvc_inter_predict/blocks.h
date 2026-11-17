/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_vipm_geometry(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
                          uint64_t *nx, uint64_t *ny, uint64_t *ciip, uint64_t *dmvr, uint64_t *bdof,
                          uint64_t *chroma, uint64_t *lmcs)
{
    const VVCLocalContext *lc = vipm(handle)->lc;
    const CodingUnit *cu = lc->cu;
    *x = cu->x0; *y = cu->y0; *w = cu->cb_width; *h = cu->cb_height;
    *nx = cu->pu.mi.num_sb_x; *ny = cu->pu.mi.num_sb_y;
    *ciip = cu->ciip_flag; *dmvr = cu->pu.dmvr_flag; *bdof = cu->pu.bdof_flag;
    *chroma = lc->fc->ps.sps->r->sps_chroma_format_idc; *lmcs = lc->sc->sh.r->sh_lmcs_used_flag;
    return true;
}

bool ff_vive_vipm_available(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    ff_vvc_set_neighbour_available(vipm(handle)->lc, x, y, w, h);
    return true;
}
bool ff_vive_vipm_motion(uint64_t handle, uint64_t x, uint64_t y, uint64_t *flags)
{
    VVCBlockPrediction *p = vipm(handle);
    p->original = p->decoded = *ff_vvc_get_mvf(p->lc->fc, x, y);
    p->mv = &p->decoded; p->orig = &p->original;
    *flags = p->decoded.pred_flag;
    return true;
}
bool ff_vive_vipm_refine(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                        uint64_t before, uint64_t *after)
{
    VVCBlockPrediction *p = vipm(handle);
    int bdof = before;
    dmvr_mv_refine(p->lc, &p->decoded, &p->original, &bdof, p->refs[0]->ref, p->refs[1]->ref, x, y, w, h);
    *after = bdof;
    return true;
}
bool ff_vive_vipm_store(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCBlockPrediction *p = vipm(handle);
    set_dmvr_info(p->lc->fc, x, y, w, h, &p->decoded);
    return true;
}
bool ff_vive_vipm_first(uint64_t handle, uint64_t rs, uint64_t *cu)
{
    *cu = (uintptr_t)vipm(handle)->lc->fc->tab.cus[rs];
    return true;
}
bool ff_vive_vipm_select(uint64_t handle, uint64_t cursor, uint64_t *mode, uint64_t *tree)
{
    CodingUnit *cu = (CodingUnit *)(uintptr_t)cursor;
    vipm(handle)->lc->cu = cu;
    *mode = cu->pred_mode; *tree = cu->tree_type;
    return true;
}
bool ff_vive_vipm_kind(uint64_t handle, uint64_t *gpm, uint64_t *affine, uint64_t *ciip, uint64_t *lmcs)
{
    VVCLocalContext *lc = vipm(handle)->lc;
    *gpm = lc->cu->pu.merge_gpm_flag;
    *affine = lc->cu->pu.inter_affine_flag;
    *ciip = lc->cu->ciip_flag;
    *lmcs = lc->sc->sh.r->sh_lmcs_used_flag;
    return true;
}
bool ff_vive_vipm_next(uint64_t cursor, uint64_t *next)
{
    *next = (uintptr_t)((CodingUnit *)(uintptr_t)cursor)->next;
    return true;
}
bool ff_vive_vipm_geometric(uint64_t handle)
{
    pred_gpm_blk(vipm(handle)->lc);
    return true;
}
bool ff_vive_vipm_affine(uint64_t handle)
{
    pred_affine_blk(vipm(handle)->lc);
    return true;
}
bool ff_vive_vipm_map_luma(uint64_t handle)
{
    VVCLocalContext *lc = vipm(handle)->lc;
    VVCFrameContext *fc = lc->fc;
    CodingUnit *cu = lc->cu;
    uint8_t *dst = POS(0, cu->x0, cu->y0);
    return vipm_map_pixels(fc, dst, fc->frame->linesize[LUMA], cu->cb_width, cu->cb_height);
}

int ff_vvc_predict_inter(VVCLocalContext *lc, const int rs)
{
    VVCBlockPrediction p;
    p.lc = lc; p.refs = p.bound;
    return vive_vvc_inter_ctu((uintptr_t)&p, rs) ? 0 : AVERROR_INVALIDDATA;
}

static bool vipm_predict_ciip(VVCLocalContext *lc)
{
    VVCBlockPrediction p;
    p.lc = lc; p.refs = p.bound;
    av_assert0(lc->cu->ciip_flag);
    return vive_vvc_inter_blocks((uintptr_t)&p);
}

#ifdef FF_VVC_LMCS_FILTER_STATUS
int ff_vvc_predict_ciip(VVCLocalContext *lc)
{
    return vipm_predict_ciip(lc) ? 0 : AVERROR_INVALIDDATA;
}
#else
void ff_vvc_predict_ciip(VVCLocalContext *lc)
{
    av_assert0(vipm_predict_ciip(lc));
}
#endif
