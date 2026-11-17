/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <h26x_pixel_plane.h>
#include <vive_vvc_intra_edges.h>

static av_always_inline void FUNC(prepare_intra_edge_params)(const VVCLocalContext *lc,
    IntraEdgeParams *edge, const pixel *src, ptrdiff_t stride,
    int x, int y, int w, int h, int c_idx, int mip, int mode, int ref, int pdpc)
{
    const CodingUnit *cu = lc->cu;
    const VVCSPS *sps = lc->fc->ps.sps;
    const VVCPPS *pps = lc->fc->ps.pps;
    const int hs = sps->hshift[c_idx], vs = sps->vshift[c_idx];
    const int ch = !!c_idx, base = MAX_TB_SIZE + 3;
    uint8_t *start = lc->fc->frame->data[c_idx];
    FFVivePixelPlane plane = ff_vive_pixel_plane(start, AV_CEIL_RSHIFT(pps->width, hs),
                                                 AV_CEIL_RSHIFT(pps->height, vs), stride, sizeof(pixel));
    const uint64_t origin = plane.origin + (src - (const pixel *)start);
    pixel *left = (pixel *)edge->left_array, *top = (pixel *)edge->top_array;
    uint64_t nl, nt, smooth, keep_last, interpolation;

    av_assert0(vive_vvc_edge_shape(w, h, ch, mip, mode, ref, pdpc, cu->isp_split_type != ISP_NO_SPLIT,
                                   cu->cb_width, cu->cb_height, &nl, &nt, &smooth, &keep_last, &interpolation));
    av_assert0(vive_vvc_edge_collect((uint8_t *)left, sizeof(edge->left_array), (uint8_t *)top,
                                     sizeof(edge->top_array), plane.data, plane.bytes,
                                     (const uint8_t *)lc->ras[ch], lc->num_ras[ch] * sizeof(ReconstructedArea),
                                     base, origin, stride, BIT_DEPTH, HAVE_BIGENDIAN, x, y, ref, nl, nt,
                                     lc->na.cand_up_left, hs, vs, sps->ctb_log2_size_y, cu->x0, cu->y0,
                                     pps->width, pps->height, lc->end_of_tiles_x, lc->ctb_up_flag,
                                     lc->ctb_left_flag, sps->r->sps_entropy_coding_sync_enabled_flag));
    if (smooth) {
        pixel *fl = (pixel *)edge->filtered_left_array, *ft = (pixel *)edge->filtered_top_array;
        FUNC(ref_filter)(left + base, top + base, fl + base, ft + base, nl, nt, keep_last);
        left = fl;
        top = ft;
    }
    av_assert0(vive_vvc_edge_angular((uint8_t *)left, sizeof(edge->left_array), (uint8_t *)top,
                                     sizeof(edge->top_array), base, w, h, mode, ref, mip, nl, nt,
                                     BIT_DEPTH, HAVE_BIGENDIAN));
    if (interpolation != 2)
        edge->filter_flag = interpolation;
    edge->left = (uint8_t *)(left + base);
    edge->top = (uint8_t *)(top + base);
}
