/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_H264_DEBLOCK_ADAPTER_H
#define VIVE_H264_DEBLOCK_ADAPTER_H

#include "h264_deblock_vive.h"
#include VIVE_H264_DEBLOCK_BODY

typedef void (*H264DeblockNormal)(uint8_t *, ptrdiff_t, int, int, int8_t *);
typedef void (*H264DeblockStrong)(uint8_t *, ptrdiff_t, int, int);

static av_always_inline void h264_deblock_apply(uint8_t *pixels, int stride,
        const int16_t *bs, int spacing, int qp, int a, int b, int color, int intra,
        H264DeblockNormal normal, H264DeblockStrong strong)
{
    struct vive_h264_deblock_edge_result result = vive_h264_deblock_edge(qp + a, qp + b,
            bs[0], bs[spacing], bs[2 * spacing], bs[3 * spacing], color, intra);
    const uint64_t plan = result.out_plan;
    if (!result.ok || !plan)
        return;
    const int alpha = plan & 255, beta = (plan >> 8) & 255;
    if (plan >> 16) {
        strong(pixels, stride, alpha, beta);
    } else {
        int8_t tc[4];
        AV_WL32(tc, result.out_tc);
        normal(pixels, stride, alpha, beta, tc);
    }
}

#define H264_EDGE_ADAPTER(name, kernel, color) \
static av_always_inline void name(uint8_t *pix, int stride, const int16_t bs[4], \
                                 unsigned qp, int a, int b, const H264Context *h, int intra) \
{ \
    h264_deblock_apply(pix, stride, bs, 1, qp, a, b, color, intra, \
                       h->h264dsp.kernel, h->h264dsp.kernel ## _intra); \
}
H264_EDGE_ADAPTER(filter_mb_edgev,  h_loop_filter_luma,   0)
H264_EDGE_ADAPTER(filter_mb_edgeh,  v_loop_filter_luma,   0)
H264_EDGE_ADAPTER(filter_mb_edgecv, h_loop_filter_chroma, 1)
H264_EDGE_ADAPTER(filter_mb_edgech, v_loop_filter_chroma, 1)
#undef H264_EDGE_ADAPTER

#define H264_MBAFF_ADAPTER(name, kernel, color) \
static av_always_inline void name(const H264Context *h, uint8_t *pix, int stride, \
                                 const int16_t *bs, int spacing, int qp, int a, int b, int intra) \
{ \
    h264_deblock_apply(pix, stride, bs, spacing, qp, a, b, color, intra, \
                       h->h264dsp.kernel, h->h264dsp.kernel ## _intra); \
}
H264_MBAFF_ADAPTER(filter_mb_mbaff_edgev,  h_loop_filter_luma_mbaff,   0)
H264_MBAFF_ADAPTER(filter_mb_mbaff_edgecv, h_loop_filter_chroma_mbaff, 1)
#undef H264_MBAFF_ADAPTER

static av_always_inline uint32_t h264_deblock_vector(const int16_t xy[2])
{
    return (uint16_t)xy[0] | (uint32_t)(uint16_t)xy[1] << 16;
}

static av_always_inline int check_mv(H264SliceContext *sl, long block, long adjacent, int vertical)
{
    uint32_t refs = (uint8_t)sl->ref_cache[0][block] | (uint32_t)(uint8_t)sl->ref_cache[0][adjacent] << 8;
    uint32_t c1 = 0, n1 = 0;
    const int bidir = sl->list_count == 2;
    if (bidir) {
        refs |= (uint32_t)(uint8_t)sl->ref_cache[1][block] << 16 | (uint32_t)(uint8_t)sl->ref_cache[1][adjacent] << 24;
        c1 = h264_deblock_vector(sl->mv_cache[1][block]);
        n1 = h264_deblock_vector(sl->mv_cache[1][adjacent]);
    }
    return vive_h264_deblock_motion(refs, h264_deblock_vector(sl->mv_cache[0][block]),
            h264_deblock_vector(sl->mv_cache[0][adjacent]), c1, n1, bidir, vertical).out_strength;
}
#endif
