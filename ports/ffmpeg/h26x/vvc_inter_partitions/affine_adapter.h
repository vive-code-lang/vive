/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_part_other_motion(uint64_t frame, uint64_t x, uint64_t y, uint64_t *ax, uint64_t *ay,
                               uint64_t *bx, uint64_t *by)
{
    const MvField *m = ff_vvc_get_mvf((const VVCFrameContext *)(uintptr_t)frame, x, y);
    *ax = m->mv[0].x;
    *ay = m->mv[0].y;
    *bx = m->mv[1].x;
    *by = m->mv[1].y;
    return true;
}

static void derive_affine_mvc(MvField *dst, const VVCFrameContext *fc, const MvField *mv, int x, int y, int w, int h)
{
    uint64_t ax, ay, bx, by;
    *dst = *mv;
    av_assert0(vive_vvc_partition_chroma((uintptr_t)fc, x, y, w, h, fc->ps.sps->hshift[1], fc->ps.sps->vshift[1],
        mv->mv[0].x, mv->mv[0].y, mv->mv[1].x, mv->mv[1].y, &ax, &ay, &bx, &by));
    dst->mv[0] = (Mv){ (int32_t)ax, (int32_t)ay };
    dst->mv[1] = (Mv){ (int32_t)bx, (int32_t)by };
}

bool ff_vive_part_affine_refs(uint64_t handle, uint64_t x, uint64_t y, uint64_t *status)
{
    FFVvcPart *p = ff_vvc_part(handle);
    p->mv = ff_vvc_get_mvf(p->lc->fc, x, y);
    *status = (int64_t)pred_get_refs(p->lc, p->refs, p->mv);
    return true;
}

bool ff_vive_part_affine_scaled(uint64_t handle, uint64_t list, uint64_t *scaled)
{
    *scaled = ff_vvc_part(handle)->refs[list]->is_scaled;
    return true;
}

bool ff_vive_part_scaled_luma(uint64_t handle, uint64_t list, uint64_t offset, uint64_t stride,
                              uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFVvcPart *p = ff_vvc_part(handle);
    mc_uni_scaled(p->lc, p->lc->fc->frame->data[LUMA]+(ptrdiff_t)offset, (ptrdiff_t)stride,
                  p->refs[list], p->mv, x, y, w, h, LUMA);
    return true;
}

bool ff_vive_part_prof_uni(uint64_t handle, uint64_t list, uint64_t offset, uint64_t stride,
                           uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFVvcPart *p = ff_vvc_part(handle);
    const PredictionUnit *pu = &p->lc->cu->pu;
    luma_prof_uni(p->lc, p->lc->fc->frame->data[LUMA]+(ptrdiff_t)offset, (ptrdiff_t)stride,
                  p->refs[list]->ref, p->mv, x, y, w, h, pu->cb_prof_flag[list],
                  pu->diff_mv_x[list], pu->diff_mv_y[list]);
    return true;
}

bool ff_vive_part_prof_bi(uint64_t handle, uint64_t offset, uint64_t stride,
                          uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    FFVvcPart *p = ff_vvc_part(handle);
    luma_prof_bi(p->lc, p->lc->fc->frame->data[LUMA]+(ptrdiff_t)offset, (ptrdiff_t)stride,
                 p->refs[L0], p->refs[L1], p->mv, x, y, w, h);
    return true;
}

bool ff_vive_part_chroma_block(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                               uint64_t cw, uint64_t ch)
{
    FFVvcPart *p = ff_vvc_part(handle);
    MvField chroma;
    derive_affine_mvc(&chroma, p->lc->fc, p->mv, x, y, w, h);
    pred_regular(p->lc, &chroma, NULL, x, y, cw, ch, 0, CB);
    return true;
}

static void pred_affine_blk(VVCLocalContext *lc)
{
    const VVCSPS *sps = lc->fc->ps.sps;
    const CodingUnit *cu = lc->cu;
    const MotionInfo *mi = &cu->pu.mi;
    FFVvcPart p;
    p.lc = lc;
    av_assert0(vive_vvc_partition_affine((uintptr_t)&p, cu->x0, cu->y0, cu->cb_width, cu->cb_height,
        mi->num_sb_x, mi->num_sb_y, sps->r->sps_chroma_format_idc, sps->hshift[1], sps->vshift[1],
        mi->pred_flag, PF_BI, PF_L0));
}
