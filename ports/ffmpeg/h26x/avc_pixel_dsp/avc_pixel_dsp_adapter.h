/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/intreadwrite.h"
#include "overlap_view.h"
#ifdef VIVE_AVC_PIXEL_DSP_LOCAL
#include VIVE_AVC_PIXEL_DSP_LOCAL
#else
#include "vive_avc_pixel_dsp.h"
#endif

/* FFmpeg positions the pointer on Q0. Lend the bounding rectangle once,
 * including when the caller traverses the plane in reverse row order. */
static inline void avc_deblock_span(uint8_t *q, ptrdiff_t stride, int alpha, int beta,
                                    const int8_t *tc, int depth, int vertical,
                                    int lanes, int luma, int intra)
{
    const ptrdiff_t sample = 1 + (depth > 8);
    stride = (stride >> (depth > 8)) * sample;
    const ptrdiff_t across = vertical ? stride : sample;
    const ptrdiff_t along = vertical ? sample : stride;
    const ptrdiff_t radius = luma ? (intra ? 4 : 3) : 2;
    const ptrdiff_t first = -radius * across, last = (radius - 1) * across;
    const ptrdiff_t end = (4 * lanes - 1) * along;
    const ptrdiff_t lo = FFMIN(first, last) + FFMIN(end, 0);
    const ptrdiff_t hi = FFMAX(first, last) + FFMAX(end, 0);
    av_assert0(vive_avc_deblock_edge(q + lo, hi - lo + sample, -lo, across, along,
                                    depth, HAVE_BIGENDIAN, alpha, beta, tc ? AV_RL32(tc) : 0,
                                    lanes, luma, intra));
}

/* Source and destination share FFmpeg's signed row pitch. The adapter
 * describes the two bounding spans, including any shared storage. */
static inline void avc_weight_span(uint8_t *dst, uint8_t *src, ptrdiff_t stride, int height,
                                   int denom, int wd, int ws, int offset, int depth, int width)
{
    if (height <= 0)
        return;
    const ptrdiff_t bytes = 1 + (depth > 8);
    stride = (stride >> (depth > 8)) * bytes;
    const ptrdiff_t last = (height - 1) * stride;
    const ptrdiff_t lo = FFMIN(0, last);
    const size_t size = FFMAX(0, last) - lo + width * bytes;
    if (!src) {
        av_assert0(vive_avc_weight_block(dst + lo, size, -lo, stride, width, height, depth,
                                         HAVE_BIGENDIAN, denom, wd, offset));
    } else {
        FFViveOverlapView in = ff_vive_overlap_view(src + lo, size, dst + lo, size);
        av_assert0(vive_avc_biweight_block(in.prefix, in.before, in.suffix, in.after,
                                           dst + lo, size, in.middle, in.shared, -lo, stride,
                                           width, height, depth, HAVE_BIGENDIAN, denom, wd, ws, offset));
    }
}

#define AVC_WEIGHT(D, W) \
static void avc_weight_##D##_##W(uint8_t *d, ptrdiff_t s, int h, int denom, int w, int o) \
{ avc_weight_span(d, NULL, s, h, denom, w, 0, o, D, W); } \
static void avc_biweight_##D##_##W(uint8_t *d, uint8_t *src, ptrdiff_t s, int h, int denom, int wd, int ws, int o) \
{ avc_weight_span(d, src, s, h, denom, wd, ws, o, D, W); }

#define AVC_WEIGHT_WIDTHS(D) AVC_WEIGHT(D, 16) AVC_WEIGHT(D, 8) AVC_WEIGHT(D, 4) AVC_WEIGHT(D, 2)
AVC_WEIGHT_WIDTHS(8)
AVC_WEIGHT_WIDTHS(9)
AVC_WEIGHT_WIDTHS(10)
AVC_WEIGHT_WIDTHS(12)
AVC_WEIGHT_WIDTHS(14)
#undef AVC_WEIGHT_WIDTHS
#undef AVC_WEIGHT

#define AVC_EDGE(D, name, vertical, lanes, luma) \
static void avc_##name##_##D(uint8_t *q, ptrdiff_t stride, int a, int b, int8_t *tc) \
{ avc_deblock_span(q, stride, a, b, tc, D, vertical, lanes, luma, 0); } \
static void avc_##name##_intra_##D(uint8_t *q, ptrdiff_t stride, int a, int b) \
{ avc_deblock_span(q, stride, a, b, NULL, D, vertical, lanes, luma, 1); }

#define AVC_EDGES(D) \
    AVC_EDGE(D, v_luma, 1, 4, 1) \
    AVC_EDGE(D, h_luma, 0, 4, 1) \
    AVC_EDGE(D, h_luma_mbaff, 0, 2, 1) \
    AVC_EDGE(D, v_chroma, 1, 2, 0) \
    AVC_EDGE(D, h_chroma, 0, 2, 0) \
    AVC_EDGE(D, h_chroma_mbaff, 0, 1, 0) \
    AVC_EDGE(D, h_chroma422, 0, 4, 0) \
    AVC_EDGE(D, h_chroma422_mbaff, 0, 2, 0)
AVC_EDGES(8)
AVC_EDGES(9)
AVC_EDGES(10)
AVC_EDGES(12)
AVC_EDGES(14)
#undef AVC_EDGES
#undef AVC_EDGE

#define AVC_PAIR(field, impl, D) \
    c->field = avc_##impl##_##D; \
    c->field##_intra = avc_##impl##_intra_##D
#define AVC_WEIGHT_PAIR(slot, D, W) \
    c->weight_pixels_tab[slot] = avc_weight_##D##_##W; \
    c->biweight_pixels_tab[slot] = avc_biweight_##D##_##W
#define AVC_INSTALL(D) \
    AVC_WEIGHT_PAIR(0, D, 16); \
    AVC_WEIGHT_PAIR(1, D, 8); \
    AVC_WEIGHT_PAIR(2, D, 4); \
    AVC_WEIGHT_PAIR(3, D, 2); \
    AVC_PAIR(v_loop_filter_luma, v_luma, D); \
    AVC_PAIR(h_loop_filter_luma, h_luma, D); \
    AVC_PAIR(h_loop_filter_luma_mbaff, h_luma_mbaff, D); \
    AVC_PAIR(v_loop_filter_chroma, v_chroma, D); \
    if (chroma <= 1) { \
        AVC_PAIR(h_loop_filter_chroma, h_chroma, D); \
        AVC_PAIR(h_loop_filter_chroma_mbaff, h_chroma_mbaff, D); \
    } else { \
        AVC_PAIR(h_loop_filter_chroma, h_chroma422, D); \
        AVC_PAIR(h_loop_filter_chroma_mbaff, h_chroma422_mbaff, D); \
    }
static inline void avc_pixel_dsp_init(H264DSPContext *c, int depth, int chroma)
{
    switch (depth) {
    case 9:  AVC_INSTALL(9); break;
    case 10: AVC_INSTALL(10); break;
    case 12: AVC_INSTALL(12); break;
    case 14: AVC_INSTALL(14); break;
    default: AVC_INSTALL(8); break;
    }
}
#undef AVC_INSTALL
#undef AVC_WEIGHT_PAIR
#undef AVC_PAIR
