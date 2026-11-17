/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_cu.h>
#include <hevc_cu_context.h>

#define CU(job) ((ViveCodingContext *)(uintptr_t)(job))
#define BIND(name, ...) bool ff_vive_cu_##name(__VA_ARGS__); bool ff_vive_cu_##name(__VA_ARGS__)
BIND(position, uint64_t job, uint64_t x, uint64_t y, uint64_t pred, uint64_t part, uint64_t split)
{
    CodingUnit *cu = &CU(job)->lc->cu;
    cu->x = x;
    cu->y = y;
    cu->pred_mode = pred;
    cu->part_mode = part;
    cu->intra_split_flag = split;
    return true;
}
BIND(initial_modes, uint64_t job, uint64_t value)
{
    PredictionUnit *pu = &CU(job)->lc->pu;
    return vive_hevc_cu_fill(pu->intra_pred_mode, sizeof(pu->intra_pred_mode), 0, 4, 4, 1, value);
}
#define FLAG_READ(name, call) BIND(name, uint64_t job, uint64_t *value) \
    { *value = (call); return true; }
FLAG_READ(read_bypass, ff_hevc_cu_transquant_bypass_flag_decode(CU(job)->lc))
FLAG_READ(read_pred, ff_hevc_pred_mode_decode(CU(job)->lc))
FLAG_READ(read_pcm, ff_hevc_pcm_flag_decode(CU(job)->lc))
FLAG_READ(merge, CU(job)->lc->pu.merge_flag)
FLAG_READ(root_cbf, ff_hevc_no_residual_syntax_flag_decode(CU(job)->lc))
FLAG_READ(qp_coded, CU(job)->lc->tu.is_cu_qp_delta_coded)
#undef FLAG_READ
BIND(set_bypass, uint64_t job, uint64_t flag)
{
    CU(job)->lc->cu.cu_transquant_bypass_flag = flag;
    return true;
}
BIND(bypass, uint64_t job, uint64_t x, uint64_t y, uint64_t shift)
{
    ViveCodingContext *c = CU(job);
    set_deblocking_bypass(c->layer->is_pcm, c->sps, x, y, shift);
    return true;
}
BIND(skip, uint64_t job, uint64_t lx, uint64_t ly, uint64_t cx, uint64_t cy,
     uint64_t stride, uint64_t *flag)
{
    ViveCodingContext *c = CU(job);
    *flag = ff_hevc_skip_flag_decode(c->lc, c->layer->skip_flag, lx, ly, cx, cy, stride);
    return true;
}
BIND(set_pred, uint64_t job, uint64_t mode)
{
    CU(job)->lc->cu.pred_mode = mode;
    return true;
}
BIND(read_part, uint64_t job, uint64_t shift, uint64_t *mode)
{
    *mode = ff_hevc_part_mode_decode(CU(job)->lc, CU(job)->sps, shift);
    return true;
}
BIND(set_part, uint64_t job, uint64_t mode, uint64_t split)
{
    CU(job)->lc->cu.part_mode = mode;
    CU(job)->lc->cu.intra_split_flag = split;
    return true;
}
BIND(pcm_settings, uint64_t job, uint64_t *enabled, uint64_t *minimum, uint64_t *maximum, uint64_t *no_filter)
{
    const HEVCSPS *sps = CU(job)->sps;
    *enabled = sps->pcm_enabled;
    *minimum = sps->pcm.log2_min_pcm_cb_size;
    *maximum = sps->pcm.log2_max_pcm_cb_size;
    *no_filter = sps->pcm_loop_filter_disabled;
    return true;
}
BIND(pcm, uint64_t job, uint64_t x, uint64_t y, uint64_t shift, uint64_t *status)
{
    ViveCodingContext *c = CU(job);
    *status = (int64_t)hls_pcm_sample(c->lc, c->layer, c->pps, x, y, shift);
    return true;
}
#define INTRA(name, function) BIND(name, uint64_t job, uint64_t x, uint64_t y, uint64_t shift) \
    { ViveCodingContext *c = CU(job); function(c->lc, c->layer, c->sps, x, y, shift); return true; }
INTRA(default_intra, intra_prediction_unit_default_value)
INTRA(intra, intra_prediction_unit)
#undef INTRA
BIND(prediction, uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h,
     uint64_t shift, uint64_t index, uint64_t shape)
{
    ViveCodingContext *c = CU(job);
    hls_prediction_unit(c->lc, c->layer, c->pps, c->sps, x, y, w, h, shift, index, shape);
    return true;
}
BIND(boundaries, uint64_t job, uint64_t x, uint64_t y, uint64_t shift)
{
    ViveCodingContext *c = CU(job);
    ff_hevc_deblocking_boundary_strengths(c->lc, c->layer, c->pps, x, y, shift);
    return true;
}
BIND(transform_limits, uint64_t job, uint64_t *intra, uint64_t *inter)
{
    *intra = CU(job)->sps->max_transform_hierarchy_depth_intra;
    *inter = CU(job)->sps->max_transform_hierarchy_depth_inter;
    return true;
}
BIND(transform, uint64_t job, uint64_t x, uint64_t y, uint64_t shift, uint64_t depth, uint64_t *status)
{
    static const int cbf[2] = { 0, 0 };
    ViveCodingContext *c = CU(job);
    c->lc->cu.max_trafo_depth = depth;
    *status = (int64_t)hls_transform_tree(c->lc, c->layer, c->pps, c->sps, x, y, x, y, x, y,
                                          shift, shift, 0, 0, cbf, cbf);
    return true;
}
BIND(set_qp, uint64_t job, uint64_t x, uint64_t y, uint64_t shift)
{
    ViveCodingContext *c = CU(job);
    ff_hevc_set_qPy(c->lc, c->layer, c->pps, x, y, shift);
    return true;
}
BIND(final_state, uint64_t job, uint64_t *qp, uint64_t *depth)
{
    *qp = (int64_t)CU(job)->lc->qp_y;
    *depth = CU(job)->lc->ct_depth;
    return true;
}
#define GRID(name, member) BIND(fill_##name, uint64_t job, uint64_t at, uint64_t stride, uint64_t side, uint64_t value) \
    { ViveCodingContext *c = CU(job); return vive_hevc_cu_fill((uint8_t *)c->layer->member, \
          (size_t)c->sps->min_cb_width * c->sps->min_cb_height, at, stride, side, side, value); }
GRID(skip, skip_flag)
GRID(qp, qp_y_tab)
BIND(store_depth, uint64_t job, uint64_t x, uint64_t y, uint64_t shift, uint64_t depth)
{
    ViveCodingContext *c = CU(job);
    set_ct_depth(c->sps, c->layer->tab_ct_depth, x, y, shift, depth);
    return true;
}
#undef GRID
#undef BIND
#undef CU

