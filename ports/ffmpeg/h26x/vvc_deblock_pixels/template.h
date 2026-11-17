/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_vvc_deblock_pixels.h>

#ifndef FF_VIVE_VVC_EDGE_FILTER
#define FF_VIVE_VVC_EDGE_FILTER
static void vvc_checked_edge(uint8_t *pixels, ptrdiff_t across, ptrdiff_t along,
                             const int32_t *beta, const int32_t *tc, const uint8_t *no_p,
                             const uint8_t *no_q, const uint8_t *p, const uint8_t *q,
                             int depth, int chroma, int mode)
{
    const size_t n = chroma && mode ? 4 : 2;
    const uint8_t *thresholds = (const uint8_t *)tc;
    uint64_t lower, length;
    av_assert0(vive_vvc_deblock_window(thresholds, n * sizeof(*tc), p, n, q, n, across, along, depth,
                                       HAVE_BIGENDIAN, chroma, mode, &lower, &length));
    if (length)
        av_assert0(vive_vvc_deblock(pixels + (ptrdiff_t)lower, length, (const uint8_t *)beta, n * sizeof(*beta),
                                    thresholds, n * sizeof(*tc), no_p, n, no_q, n, p, n, q, n,
                                    0 - lower, across, along, depth, HAVE_BIGENDIAN, chroma, mode));
}
#endif

static void FUNC(vvc_loop_filter_luma)(uint8_t *pixels, ptrdiff_t across, ptrdiff_t along,
    const int32_t *beta, const int32_t *tc, const uint8_t *no_p, const uint8_t *no_q,
    const uint8_t *p, const uint8_t *q, int ctb_edge)
{
    vvc_checked_edge(pixels, across, along, beta, tc, no_p, no_q, p, q, BIT_DEPTH, 0, ctb_edge);
}

static void FUNC(vvc_loop_filter_chroma)(uint8_t *pixels, ptrdiff_t across, ptrdiff_t along,
    const int32_t *beta, const int32_t *tc, const uint8_t *no_p, const uint8_t *no_q,
    const uint8_t *p, const uint8_t *q, int subsampled)
{
    vvc_checked_edge(pixels, across, along, beta, tc, no_p, no_q, p, q, BIT_DEPTH, 1, subsampled);
}

static int FUNC(vvc_loop_ladf_level)(const uint8_t *pixels, ptrdiff_t across, ptrdiff_t along)
{
    const ptrdiff_t first = FFMIN(0, -across) + FFMIN(0, 3 * along);
    const ptrdiff_t end = FFMAX(0, -across) + FFMAX(0, 3 * along) + sizeof(pixel);
    uint64_t level;
    av_assert0(vive_vvc_ladf(pixels + first, end - first, -first, across, along, BIT_DEPTH, HAVE_BIGENDIAN, &level));
    return level;
}
