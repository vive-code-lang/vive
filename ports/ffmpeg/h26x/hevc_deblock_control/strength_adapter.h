/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_hbs_pred(uint64_t tab, uint64_t index, uint64_t *flags)
{
    const MvField *fields = (const MvField *)(uintptr_t)tab;
    *flags = fields[index].pred_flag;
    return true;
}

bool ff_vive_hbs_motion(uint64_t tab, uint64_t index, uint64_t refs, uint64_t list,
                        uint64_t *picture, uint64_t *x, uint64_t *y)
{
    const MvField *field = (const MvField *)(uintptr_t)tab + index;
    const RefPicList *rpl = (const RefPicList *)(uintptr_t)refs;
    *picture = rpl[list].list[field->ref_idx[list]];
    *x = field->mv[list].x;
    *y = field->mv[list].y;
    return true;
}

bool ff_vive_hbs_refs(uint64_t frame, uint64_t x, uint64_t y, uint64_t *refs)
{
    *refs = (uintptr_t)ff_hevc_get_ref_list((const HEVCFrame *)(uintptr_t)frame, x, y);
    return true;
}

void ff_hevc_deblocking_boundary_strengths(HEVCLocalContext *lc, const HEVCLayerContext *l,
                                           const HEVCPPS *pps, int x, int y, int log_size)
{
    const HEVCSPS *sps = pps->sps;
    const HEVCContext *s = lc->parent;
    const size_t count = (size_t)l->bs_width * l->bs_height;
    av_assert0(vive_hevc_boundary_strengths((uintptr_t)s->cur_frame->tab_mvf,
               (uintptr_t)s->cur_frame, (uintptr_t)s->cur_frame->refPicList,
               l->cbf_luma, (size_t)sps->min_tb_width * sps->min_tb_height,
               l->horizontal_bs, count, l->vertical_bs, count, x, y, log_size,
               sps->log2_min_pu_size, sps->log2_min_tb_size, sps->log2_ctb_size,
               sps->min_pu_width, sps->min_tb_width, l->bs_width, lc->boundary_flags,
               s->sh.slice_loop_filter_across_slices_enabled_flag,
               pps->loop_filter_across_tiles_enabled_flag));
}
