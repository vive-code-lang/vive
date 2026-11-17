/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_inter_predict.h"

typedef struct VVCBlockPrediction {
    VVCLocalContext *lc;
    MvField decoded, original;
    const MvField *mv, *orig;
    VVCRefPic *bound[2], **refs;
    uint8_t *dst, *inter;
    ptrdiff_t pitch, inter_pitch;
} VVCBlockPrediction;

static av_always_inline VVCBlockPrediction *vipm(uint64_t handle)
{
    return (VVCBlockPrediction *)(uintptr_t)handle;
}

bool ff_vive_vipm_reference(uint64_t handle, uint64_t list, uint64_t *found, uint64_t *scaled)
{
    VVCBlockPrediction *p = vipm(handle);
    VVCRefPic *ref = p->lc->sc->rpl[list].refs + p->mv->ref_idx[list];
    p->refs[list] = ref;
    *found = ref->ref != NULL;
    *scaled = *found && ref->is_scaled;
    return true;
}

static int pred_get_refs(const VVCLocalContext *lc, VVCRefPic *refs[2], const MvField *mv)
{
    VVCBlockPrediction p;
    uint64_t ok, scaled;
    p.lc = (VVCLocalContext *)lc; p.mv = mv; p.refs = refs;
    av_assert0(vive_vvc_inter_refs((uintptr_t)&p, mv->pred_flag, &ok, &scaled));
    return ok ? 0 : AVERROR_INVALIDDATA;
}

bool ff_vive_vipm_shift(uint64_t handle, uint64_t c, uint64_t *hs, uint64_t *vs)
{
    const VVCSPS *sps = vipm(handle)->lc->fc->ps.sps;
    *hs = sps->hshift[c];
    *vs = sps->vshift[c];
    return true;
}

bool ff_vive_vipm_plane(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t use_tmp)
{
    VVCBlockPrediction *p = vipm(handle);
    const VVCFrameContext *fc = p->lc->fc;
    p->pitch = fc->frame->linesize[c];
    p->dst = fc->frame->data[c] + (ptrdiff_t)y * p->pitch + (x << fc->ps.sps->pixel_shift);
    uint8_t *destinations[] = { p->dst, (uint8_t *)p->lc->ciip_tmp };
    ptrdiff_t strides[] = { p->pitch, MAX_PB_SIZE * sizeof(uint16_t) };
    p->inter = destinations[use_tmp];
    p->inter_pitch = strides[use_tmp];
    return true;
}

bool ff_vive_vipm_one(uint64_t handle, uint64_t list, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCBlockPrediction *p = vipm(handle);
    mc_uni(p->lc, p->inter, p->inter_pitch, p->refs[list]->ref, p->mv, x, y, w, h, c);
    return true;
}
bool ff_vive_vipm_one_scaled(uint64_t handle, uint64_t list, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCBlockPrediction *p = vipm(handle);
    mc_uni_scaled(p->lc, p->inter, p->inter_pitch, p->refs[list], p->mv, x, y, w, h, c);
    return true;
}
bool ff_vive_vipm_both(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t bdof)
{
    VVCBlockPrediction *p = vipm(handle);
    mc_bi(p->lc, p->inter, p->inter_pitch, p->refs[0]->ref, p->refs[1]->ref, p->mv, p->orig, x, y, w, h, c, bdof);
    return true;
}
bool ff_vive_vipm_both_scaled(uint64_t handle, uint64_t c, uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    VVCBlockPrediction *p = vipm(handle);
    mc_bi_scaled(p->lc, p->inter, p->inter_pitch, p->refs[0], p->refs[1], p->mv, x, y, w, h, c);
    return true;
}

bool ff_vive_vipm_neighbours(uint64_t handle, uint64_t *ctb, uint64_t *left, uint64_t *up,
                            uint64_t *log, uint64_t *pitch)
{
    const VVCLocalContext *lc = vipm(handle)->lc;
    *ctb = lc->fc->ps.sps->ctb_log2_size_y;
    *left = lc->ctb_left_flag; *up = lc->ctb_up_flag;
    *log = MIN_PU_LOG2; *pitch = lc->fc->ps.pps->min_pu_width;
    return true;
}
bool ff_vive_vipm_grid(uint64_t handle, uint64_t index, uint64_t *flag)
{
    *flag = vipm(handle)->lc->fc->tab.mvf[index].pred_flag;
    return true;
}

bool ff_vive_vipm_intra(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t c)
{
    VVCLocalContext *lc = vipm(handle)->lc;
    lc->fc->vvcdsp.intra.intra_pred(lc, x, y, w, h, c);
    return true;
}
static bool vipm_map_pixels(const VVCFrameContext *fc, uint8_t *dst, ptrdiff_t stride, int w, int h)
{
#ifdef FF_VVC_LMCS_FILTER_STATUS
    return fc->vvcdsp.lmcs.filter(dst, stride, w, h, &fc->ps.lmcs.fwd_lut) >= 0;
#else
    fc->vvcdsp.lmcs.filter(dst, stride, w, h, &fc->ps.lmcs.fwd_lut);
    return true;
#endif
}

bool ff_vive_vipm_map_inter(uint64_t handle, uint64_t w, uint64_t h)
{
    VVCBlockPrediction *p = vipm(handle);
    const VVCFrameContext *fc = p->lc->fc;
    return vipm_map_pixels(fc, p->inter, p->inter_pitch, w, h);
}
bool ff_vive_vipm_blend(uint64_t handle, uint64_t w, uint64_t h, uint64_t weight)
{
    VVCBlockPrediction *p = vipm(handle);
    p->lc->fc->vvcdsp.inter.put_ciip(p->dst, p->pitch, w, h, p->inter, p->inter_pitch, weight);
    return true;
}
