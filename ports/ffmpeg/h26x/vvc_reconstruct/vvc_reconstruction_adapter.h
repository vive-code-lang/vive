/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_reconstruct.h"

static av_always_inline VVCLocalContext *vrc_context(uint64_t handle)
{
    return (VVCLocalContext *)(uintptr_t)handle;
}

static av_always_inline CodingUnit *vrc_coding_unit(uint64_t handle)
{
    return (CodingUnit *)(uintptr_t)handle;
}

static av_always_inline TransformUnit *vrc_transform_unit(uint64_t handle)
{
    return (TransformUnit *)(uintptr_t)handle;
}

bool ff_vive_vrc_begin(uint64_t job, uint64_t rs, uint64_t *first,
                       uint64_t *ctb, uint64_t *chroma, uint64_t *ibc)
{
    VVCLocalContext *lc = vrc_context(job);
    const VVCSPS *sps = lc->fc->ps.sps;
    lc->num_ras[0] = lc->num_ras[1] = 0;
    lc->lmcs.x_vpdu = lc->lmcs.y_vpdu = -1;
    *first = (uintptr_t)lc->fc->tab.cus[rs];
    *ctb = sps->ctb_log2_size_y;
    *chroma = sps->r->sps_chroma_format_idc;
    *ibc = sps->r->sps_ibc_enabled_flag;
    return true;
}

bool ff_vive_vrc_neighbours(uint64_t job, uint64_t x, uint64_t y, uint64_t rx, uint64_t ry, uint64_t rs)
{
    ff_vvc_decode_neighbour(vrc_context(job), x, y, rx, ry, rs);
    return true;
}

bool ff_vive_vrc_rectangle(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h)
{
    const CodingUnit *cu = vrc_coding_unit(handle);
    *x = cu->x0;
    *y = cu->y0;
    *w = cu->cb_width;
    *h = cu->cb_height;
    return true;
}

bool ff_vive_vrc_cu(uint64_t job, uint64_t handle, uint64_t *mode, uint64_t *tree,
                    uint64_t *coded, uint64_t *ciip, uint64_t *first,
                    uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h)
{
    CodingUnit *cu = vrc_coding_unit(handle);
    vrc_context(job)->cu = cu;
    *mode = cu->pred_mode;
    *tree = cu->tree_type;
    *coded = cu->coded_flag;
    *ciip = cu->ciip_flag;
    *first = (uintptr_t)cu->tus.head;
    return ff_vive_vrc_rectangle(handle, x, y, w, h);
}

bool ff_vive_vrc_next_cu(uint64_t handle, uint64_t *next)
{
    *next = (uintptr_t)vrc_coding_unit(handle)->next;
    return true;
}

bool ff_vive_vrc_tu(uint64_t handle, uint64_t *x, uint64_t *y, uint64_t *w, uint64_t *h)
{
    const TransformUnit *tu = vrc_transform_unit(handle);
    *x = tu->x0;
    *y = tu->y0;
    *w = tu->width;
    *h = tu->height;
    return true;
}

bool ff_vive_vrc_next_tu(uint64_t handle, uint64_t *next)
{
    *next = (uintptr_t)vrc_transform_unit(handle)->next;
    return true;
}

bool ff_vive_vrc_partitions(uint64_t handle, uint64_t *split, uint64_t *count, uint64_t *chroma_mode)
{
    const CodingUnit *cu = vrc_coding_unit(handle);
    *split = cu->isp_split_type;
    *count = cu->num_intra_subpartitions;
    *chroma_mode = cu->intra_pred_mode_c;
    return true;
}

bool ff_vive_vrc_area_state(uint64_t job, uint64_t channel, uint64_t *index, uint64_t *capacity,
                            uint64_t *hs, uint64_t *vs)
{
    const VVCLocalContext *lc = vrc_context(job);
    *index = lc->num_ras[channel];
    *capacity = FF_ARRAY_ELEMS(lc->ras[channel]);
    *hs = lc->fc->ps.sps->hshift[channel];
    *vs = lc->fc->ps.sps->vshift[channel];
    return true;
}

bool ff_vive_vrc_area(uint64_t job, uint64_t channel, uint64_t index,
                      uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCLocalContext *lc = vrc_context(job);
    lc->ras[channel][index] = (ReconstructedArea){ .x = x, .y = y, .w = w, .h = h };
    lc->num_ras[channel]++;
    return true;
}

bool ff_vive_vrc_available(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    ff_vvc_set_neighbour_available(vrc_context(job), x, y, w, h);
    return true;
}

bool ff_vive_vrc_predict(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t component)
{
    VVCLocalContext *lc = vrc_context(job);
    lc->fc->vvcdsp.intra.intra_pred(lc, x, y, w, h, component);
    return true;
}

bool ff_vive_vrc_cclm(uint64_t job, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCLocalContext *lc = vrc_context(job);
    lc->fc->vvcdsp.intra.intra_cclm_pred(lc, x, y, w, h);
    return true;
}

bool ff_vive_vrc_inverse(uint64_t job, uint64_t handle, uint64_t channel)
{
    itransform(vrc_context(job), vrc_transform_unit(handle), channel);
    return true;
}

bool ff_vive_vrc_ciip(uint64_t job, uint64_t *status)
{
#ifdef FF_VVC_LMCS_FILTER_STATUS
    *status = (uint32_t)ff_vvc_predict_ciip(vrc_context(job));
#else
    ff_vvc_predict_ciip(vrc_context(job));
    *status = 0;
#endif
    return true;
}

bool ff_vive_vrc_free(uint64_t job, uint64_t rs)
{
    ff_vvc_ctu_free_cus(vrc_context(job)->fc->tab.cus + rs);
    return true;
}

bool ff_vive_vrc_layout(uint64_t job, uint64_t c, uint64_t *hs, uint64_t *vs, uint64_t *pixels,
                        uint64_t *ctb, uint64_t *ring)
{
    const VVCFrameContext *fc = vrc_context(job)->fc;
    const VVCSPS *sps = fc->ps.sps;
    *hs = sps->hshift[c];
    *vs = sps->vshift[c];
    *pixels = sps->pixel_shift;
    *ctb = sps->ctb_log2_size_y;
    *ring = fc->tab.sz.ibc_buffer_width;
    return true;
}

bool ff_vive_vrc_vector(uint64_t job, uint64_t *x, uint64_t *y)
{
    const Mv *v = &vrc_context(job)->cu->pu.mi.mv[L0][0];
    *x = v->x;
    *y = v->y;
    return true;
}

static av_always_inline uint8_t *vrc_pixel(const AVFrame *frame, int c, ptrdiff_t byte_x, ptrdiff_t y)
{
    return frame->data[c] + y * frame->linesize[c] + byte_x;
}

bool ff_vive_vrc_transfer(uint64_t job, uint64_t c, uint64_t fill, uint64_t fx, uint64_t fy,
                          uint64_t bx, uint64_t by, uint64_t stride, uint64_t width, uint64_t height)
{
    VVCFrameContext *fc = vrc_context(job)->fc;
    const ptrdiff_t pitch = fc->frame->linesize[c];
    uint8_t *frame = vrc_pixel(fc->frame, c, fx, fy);
    uint8_t *ring = fc->tab.ibc_vir_buf[c] + by * stride + bx;
    if (fill)
        av_image_copy_plane(ring, stride, frame, pitch, width, height);
    else
        av_image_copy_plane(frame, pitch, ring, stride, width, height);
    return true;
}

bool ff_vive_vrc_palette_count(uint64_t handle, uint64_t *count)
{
    *count = vrc_transform_unit(handle)->nb_tbs;
    return true;
}

bool ff_vive_vrc_palette_block(uint64_t handle, uint64_t i, uint64_t *c, uint64_t *w, uint64_t *h)
{
    const TransformBlock *tb = &vrc_transform_unit(handle)->tbs[i];
    *c = tb->c_idx;
    *w = tb->tb_width;
    *h = tb->tb_height;
    return true;
}

bool ff_vive_vrc_palette_copy(uint64_t job, uint64_t handle, uint64_t i, uint64_t c,
                              uint64_t x, uint64_t y, uint64_t width, uint64_t height)
{
    AVFrame *frame = vrc_context(job)->fc->frame;
    const TransformBlock *tb = &vrc_transform_unit(handle)->tbs[i];
    av_image_copy_plane(vrc_pixel(frame, c, x, y), frame->linesize[c],
                        (const uint8_t *)tb->coeffs, width, width, height);
    return true;
}

int ff_vvc_palette_derive_scale(VVCLocalContext *lc, const TransformUnit *tu, TransformBlock *tb)
{
    uint64_t scale;
    derive_qp(lc, tu, tb);
    av_assert0(vive_vvc_palette_scale(tb->qp, lc->fc->ps.sps->r->sps_min_qp_prime_ts, &scale));
    return scale;
}

int ff_vvc_reconstruct(VVCLocalContext *lc, const int rs, const int rx, const int ry)
{
    uint64_t status;
    av_assert0(vive_vvc_reconstruct_ctu((uintptr_t)lc, rs, rx, ry, (uint32_t)AVERROR_INVALIDDATA, &status));
    return (int32_t)status;
}
