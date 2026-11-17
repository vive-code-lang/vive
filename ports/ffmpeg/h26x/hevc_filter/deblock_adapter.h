/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"

/* The FFmpeg callback points to Q0, in the middle of an edge. Describe
 * its signed-stride rectangle as one mutable view for the checked worker. */
static inline void ff_vive_deblock_edge(uint8_t *q0, ptrdiff_t across, ptrdiff_t along,
                                        int depth, int beta, const int32_t tc[2],
                                        const uint8_t no_p[2], const uint8_t no_q[2],
                                        int luma)
{
    const int radius = luma ? 4 : 2;
    const ptrdiff_t first = -radius * across, last = (radius - 1) * across;
    const ptrdiff_t lo = FFMIN(first, last) + FFMIN(0, 7 * along);
    const ptrdiff_t hi = FFMAX(first, last) + FFMAX(0, 7 * along);
    const int bytes = 1 + (depth > 8);
    av_assert0(vive_hevc_deblock(q0 + lo, hi - lo + bytes, -lo, across, along, depth,
                                 HAVE_BIGENDIAN, beta, tc[0], tc[1],
                                 !!no_p[0] | (!!no_p[1] << 1),
                                 !!no_q[0] | (!!no_q[1] << 1), luma));
}

#define FF_VIVE_DEBLOCK_DEPTH(D) \
static void ff_vive_h_deblock_luma_##D(uint8_t *q, ptrdiff_t stride, int beta, \
                                      const int32_t *tc, const uint8_t *p, const uint8_t *s) \
{ ff_vive_deblock_edge(q, stride, 1 + (D > 8), D, beta, tc, p, s, 1); } \
static void ff_vive_v_deblock_luma_##D(uint8_t *q, ptrdiff_t stride, int beta, \
                                      const int32_t *tc, const uint8_t *p, const uint8_t *s) \
{ ff_vive_deblock_edge(q, 1 + (D > 8), stride, D, beta, tc, p, s, 1); } \
static void ff_vive_h_deblock_chroma_##D(uint8_t *q, ptrdiff_t stride, \
                                        const int32_t *tc, const uint8_t *p, const uint8_t *s) \
{ ff_vive_deblock_edge(q, stride, 1 + (D > 8), D, 0, tc, p, s, 0); } \
static void ff_vive_v_deblock_chroma_##D(uint8_t *q, ptrdiff_t stride, \
                                        const int32_t *tc, const uint8_t *p, const uint8_t *s) \
{ ff_vive_deblock_edge(q, 1 + (D > 8), stride, D, 0, tc, p, s, 0); }

FF_VIVE_DEBLOCK_DEPTH(8)
FF_VIVE_DEBLOCK_DEPTH(9)
FF_VIVE_DEBLOCK_DEPTH(10)
FF_VIVE_DEBLOCK_DEPTH(12)
#undef FF_VIVE_DEBLOCK_DEPTH

#define FF_VIVE_INSTALL_DEBLOCK(D) \
    dsp->hevc_h_loop_filter_luma   = dsp->hevc_h_loop_filter_luma_c   = ff_vive_h_deblock_luma_##D; \
    dsp->hevc_v_loop_filter_luma   = dsp->hevc_v_loop_filter_luma_c   = ff_vive_v_deblock_luma_##D; \
    dsp->hevc_h_loop_filter_chroma = dsp->hevc_h_loop_filter_chroma_c = ff_vive_h_deblock_chroma_##D; \
    dsp->hevc_v_loop_filter_chroma = dsp->hevc_v_loop_filter_chroma_c = ff_vive_v_deblock_chroma_##D;

static inline void ff_vive_hevc_deblock_init(HEVCDSPContext *dsp, int depth)
{
    switch (depth) {
    case 9:  FF_VIVE_INSTALL_DEBLOCK(9) break;
    case 10: FF_VIVE_INSTALL_DEBLOCK(10) break;
    case 12: FF_VIVE_INSTALL_DEBLOCK(12) break;
    default: FF_VIVE_INSTALL_DEBLOCK(8) break;
    }
}
#undef FF_VIVE_INSTALL_DEBLOCK
