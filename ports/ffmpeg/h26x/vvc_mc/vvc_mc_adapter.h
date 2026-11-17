/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#ifdef VIVE_VVC_MC_LOCAL
#include VIVE_VVC_MC_LOCAL
#else
#include "vvc_mc.h"
#endif

/* The VVC DSP exposes separate function-pointer signatures for each prediction
 * result. Surface selects each operation and the C boundary binds its arguments. */
typedef struct FFVMCPrediction {
    VVCLocalContext *lc;
    const VVCFrame *frames[2];
    const VVCRefPic *pictures[2];
    const Mv *motion, *original;
    const MvField *field;
    uint8_t *dst;
    ptrdiff_t stride;
    int16_t *tmp;
    const int16_t *diff_x, *diff_y;
    int x, y, w, h, component;

    const uint8_t *src;
    ptrdiff_t src_stride;
    int src_height;
    int pos_x, pos_y, dx, dy;
    const int8_t *hf, *vf;
    int chroma, slot, horizontal, vertical;
} FFVMCPrediction;

static FFVMCPrediction *vmc_job(uint64_t job)
{
    return (FFVMCPrediction *)(uintptr_t)job;
}

static int16_t *vmc_target(FFVMCPrediction *j, unsigned index, unsigned padded)
{
    int16_t *planes[] = { j->tmp, j->lc->tmp, j->lc->tmp1, j->lc->tmp2 };
    return planes[index] + padded * PROF_TEMP_OFFSET;
}

bool ff_vmc_block(uint64_t job, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h,
                  uint64_t *component, uint64_t *hs, uint64_t *vs, uint64_t *half,
                  uint64_t *wrap, uint64_t *affine)
{
    FFVMCPrediction *j = vmc_job(job);
    const VVCSPS *sps = j->lc->fc->ps.sps;
    *x = j->x; *y = j->y; *w = j->w; *h = j->h;
    *component = j->component;
    *hs = sps->hshift[j->component]; *vs = sps->vshift[j->component];
    *half = j->lc->cu->pu.mi.hpel_if_idx;
    *wrap = j->lc->fc->ps.pps->r->pps_ref_wraparound_enabled_flag;
    *affine = j->lc->cu->pu.inter_affine_flag;
    return true;
}

bool ff_vmc_vector(uint64_t job, uint64_t list, uint64_t original, uint64_t *x, uint64_t *y)
{
    FFVMCPrediction *j = vmc_job(job);
    const Mv *vectors[] = { j->motion, j->original };
    *x = vectors[original][list].x; *y = vectors[original][list].y;
    return true;
}

bool ff_vmc_scaled_position(uint64_t job, uint64_t list, uint64_t *x, uint64_t *y,
                            uint64_t *dx, uint64_t *dy, uint64_t *scale_x, uint64_t *scale_y)
{
    FFVMCPrediction *j = vmc_job(job);
    const VVCRefPic *ref = j->pictures[list];
    scaled_ref_pos_and_step(j->lc, ref, &j->motion[list], j->x, j->y, j->component,
                            &j->pos_x, &j->pos_y, &j->dx, &j->dy);
    *x = j->pos_x; *y = j->pos_y; *dx = j->dx; *dy = j->dy;
    *scale_x = ref->scale[0]; *scale_y = ref->scale[1];
    return true;
}

bool ff_vmc_edge(uint64_t job, uint64_t list, uint64_t anchor_x, uint64_t anchor_y,
                 uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t wrap,
                 uint64_t chroma, uint64_t before, uint64_t after)
{
    FFVMCPrediction *j = vmc_job(job);
    const VVCFrame *ref = j->frames[list];
    j->src = ref->frame->data[j->component];
    j->src_stride = ref->frame->linesize[j->component];
    j->src_height = h;
    emulated_edge(j->lc, j->lc->edge_emu_buffer, &j->src, &j->src_stride, ref,
                  anchor_x, anchor_y, x, y, w, h, wrap, chroma, before, after);
    return true;
}

static void vmc_filter(FFVMCPrediction *j, int chroma, int slot, int fx, int fy,
                       const int8_t *hf, const int8_t *vf)
{
    j->chroma = chroma; j->slot = slot;
    j->horizontal = fx; j->vertical = fy;
    j->hf = hf; j->vf = vf;
}

bool ff_vmc_luma_filters(uint64_t job, uint64_t slot, uint64_t horizontal, uint64_t mx,
                         uint64_t vertical, uint64_t my, uint64_t fx, uint64_t fy)
{
    vmc_filter(vmc_job(job), 0, slot, fx, fy, ff_vvc_inter_luma_filters[horizontal][mx],
               ff_vvc_inter_luma_filters[vertical][my]);
    return true;
}

bool ff_vmc_chroma_filters(uint64_t job, uint64_t slot, uint64_t horizontal, uint64_t mx,
                           uint64_t vertical, uint64_t my, uint64_t fx, uint64_t fy)
{
    vmc_filter(vmc_job(job), 1, slot, fx, fy, ff_vvc_inter_chroma_filters[horizontal][mx],
               ff_vvc_inter_chroma_filters[vertical][my]);
    return true;
}

bool ff_vmc_weighting(uint64_t job, uint64_t *slice, uint64_t *uni, uint64_t *bi,
                      uint64_t *picture, uint64_t *bcw, uint64_t *ciip)
{
    FFVMCPrediction *j = vmc_job(job);
    const H266RawPPS *pps = j->lc->fc->ps.pps->r;
    *slice = j->lc->sc->sh.r->sh_slice_type;
    *uni = pps->pps_weighted_pred_flag; *bi = pps->pps_weighted_bipred_flag;
    *picture = pps->pps_wp_info_in_ph_flag;
    *bcw = j->field->bcw_idx; *ciip = j->lc->cu->ciip_flag;
    return true;
}

bool ff_vmc_weight(uint64_t job, uint64_t list, uint64_t picture,
                   uint64_t *denom, uint64_t *value, uint64_t *offset)
{
    FFVMCPrediction *j = vmc_job(job);
    const PredWeightTable *tables[] = { &j->lc->sc->sh.pwt, &j->lc->fc->ps.ph.pwt };
    const PredWeightTable *w = tables[picture];
    const int ref = j->field->ref_idx[list];
    *denom = w->log2_denom[j->chroma];
    *value = w->weight[list][j->component][ref];
    *offset = w->offset[list][j->component][ref];
    return true;
}

#define VMC_DSP(j) ((j)->lc->fc->vvcdsp.inter)
#define VMC_PUT(j, op) (VMC_DSP(j).op[(j)->chroma][(j)->slot][(j)->vertical][(j)->horizontal])
#define VMC_SCALED(j, op) (VMC_DSP(j).op[(j)->chroma][(j)->slot])
#define VMC_SCALE_ARGS(j) (j)->src, (j)->src_stride, (j)->src_height, (j)->pos_x, (j)->pos_y, (j)->dx, (j)->dy, (j)->h

bool ff_vmc_put(uint64_t job, uint64_t target, uint64_t padded, uint64_t w, uint64_t h)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_PUT(j, put)(vmc_target(j, target, padded), j->src, j->src_stride, h, j->hf, j->vf, w);
    return true;
}

bool ff_vmc_put_uni(uint64_t job)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_PUT(j, put_uni)(j->dst, j->stride, j->src, j->src_stride, j->h, j->hf, j->vf, j->w);
    return true;
}

bool ff_vmc_put_uni_w(uint64_t job, uint64_t denom, uint64_t weight, uint64_t offset)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_PUT(j, put_uni_w)(j->dst, j->stride, j->src, j->src_stride, j->h, denom, weight, offset,
                          j->hf, j->vf, j->w);
    return true;
}

bool ff_vmc_put_scaled(uint64_t job, uint64_t target)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_SCALED(j, put_scaled)(vmc_target(j, target, 0), VMC_SCALE_ARGS(j), j->hf, j->vf, j->w);
    return true;
}

bool ff_vmc_put_uni_scaled(uint64_t job)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_SCALED(j, put_uni_scaled)(j->dst, j->stride, VMC_SCALE_ARGS(j), j->hf, j->vf, j->w);
    return true;
}

bool ff_vmc_put_uni_w_scaled(uint64_t job, uint64_t denom, uint64_t weight, uint64_t offset)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_SCALED(j, put_uni_w_scaled)(j->dst, j->stride, VMC_SCALE_ARGS(j), denom, weight, offset,
                                    j->hf, j->vf, j->w);
    return true;
}

bool ff_vmc_fetch_prof(uint64_t job, uint64_t target, uint64_t mx, uint64_t my)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).fetch_samples(vmc_target(j, target, 1), j->src, j->src_stride, mx, my);
    return true;
}

bool ff_vmc_apply_prof(uint64_t job, uint64_t list, uint64_t target)
{
    FFVMCPrediction *j = vmc_job(job);
    PredictionUnit *pu = &j->lc->cu->pu;
    VMC_DSP(j).apply_prof(vmc_target(j, target, 0), vmc_target(j, 3, 1),
                           pu->diff_mv_x[list], pu->diff_mv_y[list]);
    return true;
}

bool ff_vmc_apply_prof_uni(uint64_t job)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).apply_prof_uni(j->dst, j->stride, vmc_target(j, 1, 1), j->diff_x, j->diff_y);
    return true;
}

bool ff_vmc_apply_prof_uni_w(uint64_t job, uint64_t denom, uint64_t weight, uint64_t offset)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).apply_prof_uni_w(j->dst, j->stride, vmc_target(j, 1, 1), j->diff_x, j->diff_y,
                                 denom, weight, offset);
    return true;
}

bool ff_vmc_fetch_bdof(uint64_t job, uint64_t target, uint64_t mx, uint64_t my)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).bdof_fetch_samples(vmc_target(j, target, 1), j->src, j->src_stride, mx, my, j->w, j->h);
    return true;
}

bool ff_vmc_apply_bdof(uint64_t job)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).apply_bdof(j->dst, j->stride, vmc_target(j, 1, 1), vmc_target(j, 2, 1), j->w, j->h);
    return true;
}

bool ff_vmc_average(uint64_t job)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).avg(j->dst, j->stride, j->lc->tmp, j->lc->tmp1, j->w, j->h);
    return true;
}

bool ff_vmc_weighted_average(uint64_t job, uint64_t denom, uint64_t left, uint64_t right, uint64_t offset)
{
    FFVMCPrediction *j = vmc_job(job);
    VMC_DSP(j).w_avg(j->dst, j->stride, j->lc->tmp, j->lc->tmp1, j->w, j->h, denom, left, right, offset);
    return true;
}

#undef VMC_SCALE_ARGS
#undef VMC_SCALED
#undef VMC_PUT
#undef VMC_DSP

static FFVMCPrediction vmc_prediction(VVCLocalContext *lc, int x, int y, int w, int h, int c,
                                      const VVCFrame *a, const VVCFrame *b)
{
    return (FFVMCPrediction){ .lc = lc, .x = x, .y = y, .w = w, .h = h, .component = c,
                              .frames = { a, b } };
}

static void vmc_output(FFVMCPrediction *j, uint8_t *dst, ptrdiff_t stride, const MvField *field)
{
    j->dst = dst; j->stride = stride;
    j->field = field; j->motion = field->mv;
}

static void mc(VVCLocalContext *lc, int16_t *dst, const VVCFrame *ref, const Mv *mv,
               int x, int y, int w, int h, int c)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, c, ref, NULL);
    j.tmp = dst; j.motion = mv;
    av_assert0(vive_vvc_mc_raw((uintptr_t)&j, 0, lc->cu->pu.merge_gpm_flag));
}

static void mc_scaled(VVCLocalContext *lc, int16_t *dst, const VVCRefPic *ref, const Mv *mv,
                      int x, int y, int w, int h, int c)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, c, ref->ref, NULL);
    j.tmp = dst; j.motion = mv; j.pictures[0] = ref;
    av_assert0(vive_vvc_mc_raw((uintptr_t)&j, 1, 0));
}

static void mc_uni(VVCLocalContext *lc, uint8_t *dst, ptrdiff_t stride, const VVCFrame *ref,
                   const MvField *field, int x, int y, int w, int h, int c)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, c, ref, ref);
    vmc_output(&j, dst, stride, field);
    av_assert0(vive_vvc_mc_single((uintptr_t)&j, field->pred_flag, 0, 0, 0));
}

static void mc_uni_scaled(VVCLocalContext *lc, uint8_t *dst, ptrdiff_t stride, const VVCRefPic *ref,
                          const MvField *field, int x, int y, int w, int h, int c)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, c, ref->ref, ref->ref);
    vmc_output(&j, dst, stride, field);
    j.pictures[0] = j.pictures[1] = ref;
    av_assert0(vive_vvc_mc_single((uintptr_t)&j, field->pred_flag, 1, 0, 0));
}

static void mc_bi(VVCLocalContext *lc, uint8_t *dst, ptrdiff_t stride, const VVCFrame *a,
                  const VVCFrame *b, const MvField *field, const MvField *original,
                  int x, int y, int w, int h, int c, int bdof)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, c, a, b);
    vmc_output(&j, dst, stride, field);
    j.original = original ? original->mv : NULL;
    int dmvr = lc->cu->pu.dmvr_flag;
    av_assert0(vive_vvc_mc_pair((uintptr_t)&j, 0, 0, 0, 0, 0, 0, bdof, dmvr, dmvr));
}

static void mc_bi_scaled(VVCLocalContext *lc, uint8_t *dst, ptrdiff_t stride, const VVCRefPic *a,
                         const VVCRefPic *b, const MvField *field, int x, int y, int w, int h, int c)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, c, a->ref, b->ref);
    vmc_output(&j, dst, stride, field);
    j.pictures[0] = a; j.pictures[1] = b;
    av_assert0(vive_vvc_mc_pair((uintptr_t)&j, a->is_scaled, b->is_scaled, lc->cu->pu.merge_gpm_flag,
                                0, 0, 0, 0, 0, lc->cu->pu.dmvr_flag));
}

static void luma_prof_uni(VVCLocalContext *lc, uint8_t *dst, ptrdiff_t stride, const VVCFrame *ref,
                          const MvField *field, int x, int y, int w, int h, int prof,
                          const int16_t *diff_x, const int16_t *diff_y)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, LUMA, ref, ref);
    vmc_output(&j, dst, stride, field);
    j.diff_x = diff_x; j.diff_y = diff_y;
    av_assert0(vive_vvc_mc_single((uintptr_t)&j, field->pred_flag, 0, 1, prof));
}

static void luma_prof_bi(VVCLocalContext *lc, uint8_t *dst, ptrdiff_t stride, const VVCRefPic *a,
                         const VVCRefPic *b, const MvField *field, int x, int y, int w, int h)
{
    FFVMCPrediction j = vmc_prediction(lc, x, y, w, h, LUMA, a->ref, b->ref);
    vmc_output(&j, dst, stride, field);
    j.pictures[0] = a; j.pictures[1] = b;
    av_assert0(vive_vvc_mc_pair((uintptr_t)&j, a->is_scaled, b->is_scaled, 0, 1,
                                lc->cu->pu.cb_prof_flag[0], lc->cu->pu.cb_prof_flag[1], 0, 0, 0));
}
