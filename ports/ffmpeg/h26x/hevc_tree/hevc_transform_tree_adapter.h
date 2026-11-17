/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_HEVC_TRANSFORM_TREE_LOCAL
#include VIVE_HEVC_TRANSFORM_TREE_LOCAL
#else
#include "hevc_transform_tree.h"
#endif

typedef struct FFViveTransformTree {
    HEVCLocalContext *lc;
    const HEVCLayerContext *layer;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
    int cb_x, cb_y, cb_shift;
} FFViveTransformTree;

#define TT(job) ((FFViveTransformTree *)(uintptr_t)(job))

bool ff_vive_tt_modes(uint64_t job, uint64_t luma, uint64_t chroma)
{
    HEVCLocalContext *lc = TT(job)->lc;
    lc->tu.intra_pred_mode = lc->pu.intra_pred_mode[luma];
    lc->tu.intra_pred_mode_c = lc->pu.intra_pred_mode_c[chroma];
    lc->tu.chroma_mode_c = lc->pu.chroma_mode_c[chroma];
    return true;
}

bool ff_vive_tt_split(uint64_t job, uint64_t shift, uint64_t *bit)
{
    *bit = ff_hevc_split_transform_flag_decode(TT(job)->lc, shift);
    return true;
}

bool ff_vive_tt_chroma(uint64_t job, uint64_t depth, uint64_t *bit)
{
    *bit = ff_hevc_cbf_cb_cr_decode(TT(job)->lc, depth);
    return true;
}

bool ff_vive_tt_luma(uint64_t job, uint64_t depth, uint64_t *bit)
{
    *bit = ff_hevc_cbf_luma_decode(TT(job)->lc, depth);
    return true;
}

bool ff_vive_tt_unit(uint64_t job, uint64_t x, uint64_t y, uint64_t base_x, uint64_t base_y,
                     uint64_t shift, uint64_t quadrant, uint64_t luma, uint64_t flags, uint64_t *status)
{
    FFViveTransformTree *t = TT(job);
    int cb[2] = {flags & 1, (flags >> 1) & 1};
    int cr[2] = {(flags >> 2) & 1, (flags >> 3) & 1};
    *status = (int64_t)hls_transform_unit(t->lc, t->layer, t->pps, t->sps, x, y, base_x, base_y,
                                         t->cb_x, t->cb_y, t->cb_shift, shift, quadrant, luma, cb, cr);
    return true;
}

bool ff_vive_tt_mark_luma(uint64_t job, uint64_t x, uint64_t y, uint64_t shift)
{
    FFViveTransformTree *t = TT(job);
    const HEVCSPS *sps = t->sps;
    return vive_hevc_transform_mark(t->layer->cbf_luma, (size_t)sps->min_tb_width * sps->min_tb_height,
        sps->min_tb_width, sps->width, sps->height, x, y, shift, sps->log2_min_tb_size, 1);
}

bool ff_vive_tt_strength(uint64_t job, uint64_t x, uint64_t y, uint64_t shift)
{
    FFViveTransformTree *t = TT(job);
    ff_hevc_deblocking_boundary_strengths(t->lc, t->layer, t->pps, x, y, shift);
    return true;
}

bool ff_vive_tt_bypass(uint64_t job, uint64_t x, uint64_t y, uint64_t shift)
{
    FFViveTransformTree *t = TT(job);
    set_deblocking_bypass(t->layer->is_pcm, t->sps, x, y, shift);
    return true;
}
#undef TT

static int hls_transform_tree(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                              const HEVCPPS *pps, const HEVCSPS *sps, int x, int y,
                              int base_x, int base_y, int cb_x, int cb_y, int cb_shift,
                              int shift, int depth, int quadrant, const int *cb, const int *cr)
{
    FFViveTransformTree job = {lc, layer, pps, sps, cb_x, cb_y, cb_shift};
    uint64_t status;
    int flags = cb[0] | (cb[1] << 1) | (cr[0] << 2) | (cr[1] << 3);
    if (!vive_hevc_transform_tree((uintptr_t)&job, x, y, base_x, base_y, shift, depth, quadrant,
        flags, sps->chroma_format_idc, sps->log2_min_tb_size, sps->log2_max_trafo_size,
        lc->cu.max_trafo_depth, lc->cu.intra_split_flag, lc->cu.pred_mode, lc->cu.part_mode,
        sps->max_transform_hierarchy_depth_inter, lc->parent->sh.disable_deblocking_filter_flag,
        pps->transquant_bypass_enable_flag, lc->cu.cu_transquant_bypass_flag, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
