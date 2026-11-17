/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "vive_vvc_dmvr.h"

typedef struct VVCRefinement {
    VVCLocalContext *lc;
    const VVCFrame *references[2];
    MvField *motion;
} VVCRefinement;

bool ff_vive_vdm_sample(uint64_t handle, uint64_t list, uint64_t x, uint64_t y, uint64_t width, uint64_t height,
                        uint64_t fx, uint64_t fy, uint64_t horizontal, uint64_t vertical)
{
    VVCRefinement *r = (VVCRefinement *)(uintptr_t)handle;
    VVCLocalContext *lc = r->lc;
    const VVCFrame *ref = r->references[list];
    const uint8_t *src = ref->frame->data[LUMA];
    ptrdiff_t src_stride = ref->frame->linesize[LUMA];
    const int pred_w = width, pred_h = height;
    const int wrap_enabled = lc->fc->ps.pps->r->pps_ref_wraparound_enabled_flag;
    int16_t *buffers[] = { lc->tmp, lc->tmp1 };
    MC_EMULATED_EDGE_BILINEAR(lc->edge_emu_buffer, &src, &src_stride, (int32_t)x, (int32_t)y);
    lc->fc->vvcdsp.inter.dmvr[vertical][horizontal](buffers[list], src, src_stride, pred_h, fx, fy, pred_w);
    return true;
}

bool ff_vive_vdm_sad(uint64_t handle, uint64_t x, uint64_t y, uint64_t w, uint64_t h, uint64_t *cost)
{
    const VVCLocalContext *lc = ((VVCRefinement *)(uintptr_t)handle)->lc;
    *cost = lc->fc->vvcdsp.inter.sad(lc->tmp, lc->tmp1, x, y, w, h);
    return true;
}

bool ff_vive_vdm_vector(uint64_t handle, uint64_t list, uint64_t x, uint64_t y)
{
    Mv *mv = &((VVCRefinement *)(uintptr_t)handle)->motion->mv[list];
    mv->x = (int32_t)x;
    mv->y = (int32_t)y;
    ff_vvc_clip_mv(mv);
    return true;
}

static void dmvr_mv_refine(VVCLocalContext *lc, MvField *motion, MvField *original, int *bdof,
                           const VVCFrame *ref0, const VVCFrame *ref1, int x, int y, int w, int h)
{
    uint8_t costs[5 * 5 * sizeof(uint32_t)];
    VVCRefinement context = { lc, { ref0, ref1 }, motion };
    uint64_t optical;
    *original = *motion;
    av_assert0(vive_vvc_dmvr_search((uintptr_t)&context, costs, sizeof(costs), x, y, w, h,
        motion->mv[0].x, motion->mv[0].y, motion->mv[1].x, motion->mv[1].y, *bdof, &optical));
    *bdof = optical;
}

typedef struct VVCMotionGrid {
    MvField *grid;
    const MvField *value;
} VVCMotionGrid;

bool ff_vive_vdm_field(uint64_t handle, uint64_t index)
{
    const VVCMotionGrid *r = (VVCMotionGrid *)(uintptr_t)handle;
    r->grid[index] = *r->value;
    return true;
}

static void set_dmvr_info(VVCFrameContext *fc, int x, int y, int w, int h, const MvField *motion)
{
    VVCMotionGrid context = { fc->ref->tab_dmvr_mvf, motion };
    av_assert0(vive_vvc_dmvr_store((uintptr_t)&context, x, y, w, h, MIN_PU_LOG2, fc->ps.pps->min_pu_width));
}
