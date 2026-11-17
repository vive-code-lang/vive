/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_cu.h>

#include <hevc_cu_context.h>

#define TREE(job) ((ViveCodingContext *)(uintptr_t)(job))
#define BIND(name, ...) bool ff_vive_ct_##name(__VA_ARGS__); bool ff_vive_ct_##name(__VA_ARGS__)
BIND(depth, uint64_t job, uint64_t depth)
{
    TREE(job)->lc->ct_depth = depth;
    return true;
}
BIND(split, uint64_t job, uint64_t depth, uint64_t x, uint64_t y, uint64_t *value)
{
    ViveCodingContext *t = TREE(job);
    *value = ff_hevc_split_coding_unit_flag_decode(t->lc, t->layer->tab_ct_depth, t->sps, depth, x, y);
    return true;
}
BIND(clear_luma, uint64_t job)
{
    TREE(job)->lc->tu.is_cu_qp_delta_coded = 0;
    TREE(job)->lc->tu.cu_qp_delta = 0;
    return true;
}
BIND(clear_chroma, uint64_t job)
{
    TREE(job)->lc->tu.is_cu_chroma_qp_offset_coded = 0;
    return true;
}
BIND(unit, uint64_t job, uint64_t x, uint64_t y, uint64_t shift, uint64_t *status)
{
    ViveCodingContext *t = TREE(job);
    *status = (int64_t)hls_coding_unit(t->lc, t->lc->parent, t->layer, t->pps, t->sps, x, y, shift);
    return true;
}
BIND(end, uint64_t job, uint64_t *flag)
{
    *flag = ff_hevc_end_of_slice_flag_decode(TREE(job)->lc);
    return true;
}
BIND(inherit, uint64_t job)
{
    TREE(job)->lc->qPy_pred = TREE(job)->lc->qp_y;
    return true;
}
#undef BIND
#undef TREE

static int hls_coding_quadtree(HEVCLocalContext *lc, const HEVCLayerContext *l,
                               const HEVCPPS *pps, const HEVCSPS *sps,
                               int x, int y, int shift, int depth)
{
    ViveCodingContext t = { lc, l, pps, sps };
    uint64_t status;
    if (!vive_hevc_coding_tree((uintptr_t)&t, x, y, shift, depth, sps->width, sps->height,
                               sps->log2_min_cb_size, sps->log2_ctb_size, pps->cu_qp_delta_enabled_flag,
                               pps->diff_cu_qp_delta_depth, lc->parent->sh.cu_chroma_qp_offset_enabled_flag,
                               pps->diff_cu_chroma_qp_offset_depth, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}
