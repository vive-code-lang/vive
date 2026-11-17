/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stddef.h>
#include "vive_vvc_intra_modes.h"

#define VVC_INTRA_RESULT(name, ...)                              \
    uint64_t result;                                              \
    av_assert0(vive_vvc_intra_##name(__VA_ARGS__, &result));      \
    return (int)(int64_t)result

int ff_vvc_get_mip_size_id(const int w, const int h)
{
    VVC_INTRA_RESULT(mip_size, w, h);
}
int ff_vvc_nscale_derive(const int w, const int h, const int mode)
{
    VVC_INTRA_RESULT(nscale, w, h, mode);
}
int ff_vvc_need_pdpc(const int w, const int h, const uint8_t bdpcm, const int mode, const int ref)
{
    VVC_INTRA_RESULT(pdpc, w, h, bdpcm, mode, ref);
}
int ff_vvc_ref_filter_flag_derive(const int mode)
{
    VVC_INTRA_RESULT(reference_filter, mode);
}
int ff_vvc_intra_pred_angle_derive(const int mode)
{
    VVC_INTRA_RESULT(angle, mode);
}
int ff_vvc_intra_inv_angle_derive(const int angle)
{
    VVC_INTRA_RESULT(inv_angle, angle);
}
int ff_vvc_wide_angle_mode_mapping(const CodingUnit *cu, const int w, const int h, const int c_idx,
                                   int mode)
{
    VVC_INTRA_RESULT(wide, cu->cb_width, cu->cb_height, w, h, cu->isp_split_type != ISP_NO_SPLIT, c_idx, mode);
}

/* The Surface search borrows the decoder's native rectangles in place. */
_Static_assert(sizeof(ReconstructedArea) == 16 && offsetof(ReconstructedArea, x) == 0 &&
               offsetof(ReconstructedArea, y) == 4 && offsetof(ReconstructedArea, w) == 8 &&
               offsetof(ReconstructedArea, h) == 12, "VVC rectangles use four native int32 fields");

static av_always_inline int vvc_reference_span(const VVCLocalContext *lc, int x, int y, int size,
                                               int c_idx, int top)
{
    const VVCSPS *sps = lc->fc->ps.sps;
    const VVCPPS *pps = lc->fc->ps.pps;
    const int ch = c_idx > 0, hs = sps->hshift[c_idx], vs = sps->vshift[c_idx];
    VVC_INTRA_RESULT(available, (const uint8_t *)lc->ras[ch], FFMAX(0, lc->num_ras[ch]) * sizeof(ReconstructedArea),
                     top, top ? x : y, top ? y : x, size, sps->ctb_log2_size_y, top ? hs : vs, top ? vs : hs,
                     top ? lc->cu->x0 : lc->cu->y0, top ? pps->width : pps->height, lc->end_of_tiles_x,
                     top ? lc->ctb_up_flag : lc->ctb_left_flag, sps->r->sps_entropy_coding_sync_enabled_flag,
                     HAVE_BIGENDIAN);
}
int ff_vvc_get_top_available(const VVCLocalContext *lc, const int x, const int y, int size, const int c_idx)
{
    return vvc_reference_span(lc, x, y, size, c_idx, 1);
}
int ff_vvc_get_left_available(const VVCLocalContext *lc, const int x, const int y, int size, const int c_idx)
{
    return vvc_reference_span(lc, x, y, size, c_idx, 0);
}
#undef VVC_INTRA_RESULT
