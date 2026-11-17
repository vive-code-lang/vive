/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_VP8_NATIVE_INTRA_H
#define VIVE_VP8_NATIVE_INTRA_H
#include "intra_vp8_roots.h"

typedef struct VP8IntraWindow {
    uint8_t *plane;
    size_t bytes, start;
} VP8IntraWindow;

/* AVFrame may store its scan lines bottom-up. Include the top and left
 * neighbors only when they exist, keeping the output origin in the span. */
static VP8IntraWindow vp8_intra_window(uint8_t *dst, ptrdiff_t stride, unsigned dim,
                                       int have_left, int have_top)
{
    ptrdiff_t last = (ptrdiff_t)(dim - 1) * stride, top = have_top ? -stride : 0;
    ptrdiff_t lo = FFMIN(0, FFMIN(top, last)) - !!have_left;
    ptrdiff_t hi = FFMAX(0, FFMAX(top, last)) + dim;
    return (VP8IntraWindow){ dst + lo, hi - lo, -lo };
}

static bool vp8_intra_wide(uint8_t *dst, ptrdiff_t stride, unsigned dim, unsigned mode,
                           int mx, int my)
{
    VP8IntraWindow w = vp8_intra_window(dst, stride, dim, mx, my);
    return vive_vp8_native_intra_wide(w.plane, w.bytes, mode, dim, w.start, stride);
}

static bool vp8_intra_small(uint8_t *dst, ptrdiff_t stride, unsigned plan, const uint8_t *local_right,
                            const uint8_t top[4], const uint8_t *right)
{
    const uint8_t *sources[] = { local_right, top, right };
    unsigned missing = plan >> 4 & 3;
    VP8IntraWindow w = vp8_intra_window(dst, stride, 4, !(missing & 1), !(missing & 2));
    unsigned source = plan >> 6;
    uint32_t extension = source ? AV_RL32(sources[source - 1]) : 0;
    uint8_t edge[13];
    return vive_vp8_native_intra_small(edge, sizeof(edge), w.plane, w.bytes, plan & 15,
                                      w.start, stride, missing, extension);
}
#endif
