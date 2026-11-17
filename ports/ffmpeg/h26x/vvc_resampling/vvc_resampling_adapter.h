/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VVC_RESAMPLING_ADAPTER_H
#define VIVE_VVC_RESAMPLING_ADAPTER_H
#include <vive_vvc_resampling.h>

static inline void ff_vpr_window(int size, int left, int right, int shift,
                                 int32_t *first, int32_t *last, int *extent)
{
    uint64_t a, b, n;
    vive_vpr_window(size, left, right, shift, &a, &b, &n);
    *first = a;
    *last = b;
    *extent = n;
}

static inline bool ff_vpr_candidate(const VVCFrame *cur, VVCRefPic *refp)
{
    const VVCFrame *ref = refp->ref;
    const H266RawPPS *c = cur->pps->r, *r = ref->pps->r;
    const H266RawSPS *s = cur->sps->r;
    uint64_t x, y;
    if (!vive_vpr_ratio(refp->is_scaled, cur->ref_width, ref->ref_width,
                        c->pps_pic_width_in_luma_samples, r->pps_pic_width_in_luma_samples,
                        s->sps_pic_width_max_in_luma_samples, cur->sps->min_cb_size_y, &x) ||
        !vive_vpr_ratio(refp->is_scaled, cur->ref_height, ref->ref_height,
                        c->pps_pic_height_in_luma_samples, r->pps_pic_height_in_luma_samples,
                        s->sps_pic_height_max_in_luma_samples, cur->sps->min_cb_size_y, &y))
        return false;
    if (refp->is_scaled) {
        refp->scale[0] = x;
        refp->scale[1] = y;
    }
    return true;
}

static inline void ff_vpr_position(int block, int current, int reference, int mv, int ratio,
                                   int shift, int chroma, int collocated, int *pos, int *step)
{
    uint64_t p, d;
    vive_vpr_position(block, current, reference, mv, ratio, shift, chroma, collocated, &p, &d);
    *pos = p;
    *step = d;
}
#endif
