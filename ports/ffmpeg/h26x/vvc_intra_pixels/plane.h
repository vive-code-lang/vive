/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef FF_VIVE_VVC_INTRA_PLANE_H
#define FF_VIVE_VVC_INTRA_PLANE_H
#include <vive_vvc_intra_pixels.h>

#include <h26x_pixel_plane.h>

static inline void vvi_angle(uint8_t *src, const uint8_t *main, const uint8_t *side,
                             int w, int h, ptrdiff_t stride, int c_idx, int mode, int ref,
                             int filter, int pdpc, int depth, unsigned unit, int vertical)
{
    FFVivePixelPlane dst = ff_vive_pixel_plane(src, w, h, stride, unit);
    uint64_t step, inverse, scale, main_low, main_count, side_low, side_count;
    av_assert0(vive_vvc_intra_angular_support(w, h, (int64_t)mode, ref, vertical, !!c_idx, filter, pdpc,
                                              &step, &inverse, &scale, &main_low, &main_count, &side_low, &side_count));
    const uint8_t *first = main + (ptrdiff_t)(int64_t)main_low * (ptrdiff_t)unit;
    const uint8_t *across = side_count ? side + (ptrdiff_t)(int64_t)side_low * (ptrdiff_t)unit : NULL;
    av_assert0(vive_vvc_intra_angular(dst.data, dst.bytes, first, main_count * unit, across, side_count * unit,
                                     (const uint8_t *)ff_vvc_intra_luma_filter, sizeof(ff_vvc_intra_luma_filter),
                                     w, h, stride, dst.origin, main_low, side_low, depth, HAVE_BIGENDIAN,
                                     vertical, !!c_idx, filter, ref, step, inverse, scale, pdpc));
}
#endif
