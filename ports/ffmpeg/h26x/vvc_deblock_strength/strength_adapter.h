/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_deblock_strength.h>
#include <vvc_mv_field.h>

typedef struct VVCBSJob {
    VVCLocalContext *lc;
    const CodingUnit *cu;
    const TransformUnit *tu;
} VVCBSJob;

static av_always_inline VVCBSJob *vbs_job(uint64_t handle)
{
    return (VVCBSJob *)(uintptr_t)handle;
}

bool ff_vbs_ctu(uint64_t j, uint64_t rs, uint64_t *first, uint64_t *shift)
{
    const VVCFrameContext *fc = vbs_job(j)->lc->fc;
    *first = (uintptr_t)fc->tab.cus[rs];
    *shift = fc->ps.sps->ctb_log2_size_y;
    return true;
}

bool ff_vbs_neighbours(uint64_t j, uint64_t x, uint64_t y, uint64_t rx, uint64_t ry, uint64_t rs)
{
    ff_vvc_decode_neighbour(vbs_job(j)->lc, x, y, rx, ry, rs);
    return true;
}

bool ff_vbs_cu(uint64_t j, uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
               uint64_t *tree, uint64_t *split, uint64_t *first, uint64_t *next)
{
    const CodingUnit *cu = (const CodingUnit *)(uintptr_t)handle;
    vbs_job(j)->cu = cu;
    *x = cu->x0; *y = cu->y0; *w = cu->cb_width; *h = cu->cb_height;
    *tree = cu->tree_type; *split = cu->isp_split_type;
    *first = (uintptr_t)cu->tus.head; *next = (uintptr_t)cu->next;
    return true;
}

bool ff_vbs_tu(uint64_t j, uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
               uint64_t *luma, uint64_t *chroma, uint64_t *next)
{
    const TransformUnit *tu = (const TransformUnit *)(uintptr_t)handle;
    vbs_job(j)->tu = tu;
    *x = tu->x0; *y = tu->y0; *w = tu->width; *h = tu->height;
    *luma = tu->avail[LUMA]; *chroma = tu->avail[CHROMA]; *next = (uintptr_t)tu->next;
    return true;
}

bool ff_vbs_grid(uint64_t j, uint64_t *pu, uint64_t *tu, uint64_t *cb, uint64_t *cb_shift,
                 uint64_t *ctb_log, uint64_t *ctb_width)
{
    const VVCFrameContext *fc = vbs_job(j)->lc->fc;
    const VVCPPS *p = fc->ps.pps;
    const VVCSPS *s = fc->ps.sps;
    *pu = p->min_pu_width; *tu = p->min_tu_width; *cb = p->min_cb_width;
    *cb_shift = s->min_cb_log2_size_y; *ctb_log = s->ctb_log2_size_y; *ctb_width = p->ctb_width;
    return true;
}

bool ff_vbs_block(uint64_t j, uint64_t axis, uint64_t c, uint64_t *start, uint64_t *size,
                  uint64_t *mode, uint64_t *bdpcm, uint64_t *sub, uint64_t *aff, uint64_t *shift,
                  uint64_t *coded, uint64_t *joint)
{
    const VVCBSJob *job = vbs_job(j);
    const CodingUnit *cu = job->cu;
    const VVCSPS *s = job->lc->fc->ps.sps;
    const int starts[] = { cu->y0, cu->x0 }, sizes[] = { cu->cb_height, cu->cb_width };
    const int shifts[] = { s->vshift[CHROMA], s->hshift[CHROMA] };
    *start = starts[axis]; *size = sizes[axis]; *mode = cu->pred_mode; *bdpcm = cu->bdpcm_flag[!!c];
    *sub = cu->pu.merge_subblock_flag; *aff = cu->pu.inter_affine_flag; *shift = shifts[axis];
    *coded = job->tu->coded_flag[c]; *joint = job->tu->joint_cbcr_residual_flag;
    return true;
}

bool ff_vbs_rules(uint64_t j, uint64_t *flags, uint64_t *slices, uint64_t *tiles)
{
    const VVCLocalContext *lc = vbs_job(j)->lc;
    const H266RawPPS *p = lc->fc->ps.pps->r;
    *flags = lc->boundary_flags;
    *slices = p->pps_loop_filter_across_slices_enabled_flag;
    *tiles = p->pps_loop_filter_across_tiles_enabled_flag;
    return true;
}

bool ff_vbs_subpic(uint64_t j, uint64_t other, uint64_t *a, uint64_t *b)
{
    const VVCLocalContext *lc = vbs_job(j)->lc;
    const VVCFrameContext *fc = lc->fc;
    const SliceContext *prev = fc->slices[fc->tab.slice_idx[other]];
    *a = fc->ps.sps->r->sps_loop_filter_across_subpic_enabled_flag[prev->sh.r->curr_subpic_idx];
    *b = fc->ps.sps->r->sps_loop_filter_across_subpic_enabled_flag[lc->sc->sh.r->curr_subpic_idx];
    return true;
}

bool ff_vbs_virtual(uint64_t j, uint64_t pos, uint64_t axis, uint64_t *yes)
{
    *yes = is_virtual_boundary(vbs_job(j)->lc->fc, pos, axis);
    return true;
}

bool ff_vbs_refs(uint64_t j, uint64_t *refs)
{
    *refs = (uintptr_t)vbs_job(j)->lc->sc->rpl;
    return true;
}

bool ff_vbs_refs_before(uint64_t j, uint64_t x, uint64_t y, uint64_t *refs)
{
    const VVCFrameContext *fc = vbs_job(j)->lc->fc;
    *refs = (uintptr_t)ff_vvc_get_ref_list(fc, fc->ref, x, y);
    return true;
}

bool ff_vbs_poc(uint64_t refs, uint64_t list, uint64_t index, uint64_t *poc)
{
    *poc = ((const RefPicList *)(uintptr_t)refs)[list].refs[(int8_t)index].poc;
    return true;
}

bool ff_vbs_derive(uint64_t j, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
                   uint64_t c, uint64_t axis, uint64_t rs)
{
    VVCFrameContext *fc = vbs_job(j)->lc->fc;
    const VVCPPS *p = fc->ps.pps;
    const size_t cb = (size_t)p->min_cb_width * p->min_cb_height;
    const size_t tu = (size_t)p->min_tu_width * p->min_tu_height;
    const size_t mv = (size_t)p->min_pu_width * p->min_pu_height * sizeof(MvField);
    const uint8_t *sizes[] = { fc->tab.tb_height[LUMA], fc->tab.tb_width[LUMA] };
    return vive_vvc_bs_edges(j, (const uint8_t *)fc->tab.mvf, mv, fc->tab.cpm[!!c], cb, fc->tab.pcmf[!!c], cb,
           fc->tab.tu_coded_flag[c], tu, fc->tab.tu_joint_cbcr_residual_flag, tu, sizes[axis], tu,
           fc->tab.msf, cb, fc->tab.iaf, cb, fc->tab.bs[axis][c], tu,
           fc->tab.max_len_p[axis], tu, fc->tab.max_len_q[axis], tu, x, y, w, h, c, axis, rs, HAVE_BIGENDIAN);
}

void ff_vvc_deblock_bs(VVCLocalContext *lc, const int rx, const int ry, const int rs)
{
    VVCBSJob job = { .lc = lc };
    av_assert0(vive_vvc_bs_ctu((uintptr_t)&job, rx, ry, rs));
}
