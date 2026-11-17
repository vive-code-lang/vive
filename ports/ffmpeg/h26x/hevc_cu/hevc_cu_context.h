/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_HEVC_CODING_CONTEXT_H
#define VIVE_FFMPEG_HEVC_CODING_CONTEXT_H
#include <vive_hevc_cu.h>
typedef struct ViveCodingContext {
    HEVCLocalContext *lc;
    const HEVCLayerContext *layer;
    const HEVCPPS *pps;
    const HEVCSPS *sps;
} ViveCodingContext;

static inline int ff_vive_cu_decode(HEVCLocalContext *lc, const HEVCContext *s, const HEVCLayerContext *l,
                           const HEVCPPS *pps, const HEVCSPS *sps, int x, int y, int shift)
{
    ViveCodingContext c = { lc, l, pps, sps };
    uint64_t status;
    if (!vive_hevc_coding_unit((uintptr_t)&c, x, y, shift, sps->log2_min_cb_size, sps->log2_ctb_size,
                               sps->min_cb_width, s->sh.slice_type, pps->transquant_bypass_enable_flag,
                               s->sh.disable_deblocking_filter_flag, pps->cu_qp_delta_enabled_flag,
                               pps->diff_cu_qp_delta_depth, &status))
        return AVERROR_INVALIDDATA;
    return (int)status;
}

#endif
