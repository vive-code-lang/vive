/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_motion_edges.h>

typedef struct VVCMotionCopy {
    int64_t dst, src, w, h, x, y, pic_w, pic_h;
} VVCMotionCopy;

static void emulated_edge(const VVCLocalContext *lc, uint8_t *dst,
    const uint8_t **src, ptrdiff_t *src_stride, const VVCFrame *src_frame,
    int x_sb, int y_sb, int x_off, int y_off, int block_w, int block_h, const int wrap_enabled,
    const int is_chroma, const int extra_before, const int extra_after)
{
    const VVCSPS *sps = src_frame->sps;
    const VVCPPS *pps = src_frame->pps;
    VVCMotionCopy plan[2];
    uint64_t count, offset, pitch;
    av_assert0(vive_vvc_motion_edges((uint8_t *)plan, sizeof(plan),
                                     (const uint8_t *)pps->subpic_x, sizeof(pps->subpic_x),
                                     (const uint8_t *)pps->subpic_y, sizeof(pps->subpic_y),
                                     (const uint8_t *)pps->subpic_width, sizeof(pps->subpic_width),
                                     (const uint8_t *)pps->subpic_height, sizeof(pps->subpic_height),
                                     lc->sc->sh.r->curr_subpic_idx, sps->hshift[is_chroma],
                                     sps->vshift[is_chroma], sps->min_cb_log2_size_y, pps->width,
                                     pps->ref_wraparound_offset, sps->pixel_shift, lc->fc->ps.sps->pixel_shift,
                                     EDGE_EMU_BUFFER_STRIDE, *src_stride, x_sb, y_sb, x_off, y_off,
                                     block_w, block_h, wrap_enabled, extra_before, extra_after, HAVE_BIGENDIAN,
                                     &count, &offset, &pitch));
    for (unsigned i = 0; i < count; i++) {
        const VVCMotionCopy *p = &plan[i];
        lc->fc->vdsp.emulated_edge_mc(dst + p->dst, *src + p->src, (ptrdiff_t)(int64_t)pitch,
                                     *src_stride, p->w, p->h, p->x, p->y, p->pic_w, p->pic_h);
    }
    *src = (count ? dst : *src) + (ptrdiff_t)(int64_t)offset;
    *src_stride = (ptrdiff_t)(int64_t)pitch;
}
