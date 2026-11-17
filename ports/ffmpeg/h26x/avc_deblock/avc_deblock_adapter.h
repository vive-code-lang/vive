/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifdef VIVE_AVC_DEBLOCK_LOCAL
#include VIVE_AVC_DEBLOCK_LOCAL
#else
#include <vive_avc_deblock.h>
#endif

typedef void (*AVCNormalEdge)(uint8_t *, ptrdiff_t, int, int, int8_t *);
typedef void (*AVCStrongEdge)(uint8_t *, ptrdiff_t, int, int);

static inline void ff_vive_avc_edge(uint8_t *pix, int stride, const int16_t *strength, int step,
                                   int qp, int a, int b, int chroma, int intra,
                                   AVCNormalEdge normal, AVCStrongEdge strong)
{
    uint64_t mode, alpha, beta, clips;
    if (!vive_avc_edge_thresholds((const uint8_t *)strength, (3 * step + 1) * sizeof(*strength),
                                  HAVE_BIGENDIAN, step, qp, a, b, chroma, intra,
                                  &mode, &alpha, &beta, &clips))
        return;
    if (mode == 1) {
        int8_t tc[4];
        AV_WL32(tc, clips);
        normal(pix, stride, alpha, beta, tc);
    } else if (mode == 2) {
        strong(pix, stride, alpha, beta);
    }
}

#define AVC_EDGE(name, member, chroma) \
static av_always_inline void name(uint8_t *pix, int stride, const int16_t strength[4], \
                                  unsigned qp, int a, int b, const H264Context *h, int intra) \
{ \
    ff_vive_avc_edge(pix, stride, strength, 1, qp, a, b, chroma, intra, \
                     h->h264dsp.member, h->h264dsp.member##_intra); \
}
AVC_EDGE(filter_mb_edgev,  h_loop_filter_luma,   0)
AVC_EDGE(filter_mb_edgecv, h_loop_filter_chroma, 1)
AVC_EDGE(filter_mb_edgeh,  v_loop_filter_luma,   0)
AVC_EDGE(filter_mb_edgech, v_loop_filter_chroma, 1)
#undef AVC_EDGE

#define AVC_MBAFF_EDGE(name, member, chroma) \
static av_always_inline void name(const H264Context *h, uint8_t *pix, int stride, \
                                  const int16_t *strength, int step, int qp, int a, int b, int intra) \
{ \
    ff_vive_avc_edge(pix, stride, strength, step, qp, a, b, chroma, intra, \
                     h->h264dsp.member, h->h264dsp.member##_intra); \
}
AVC_MBAFF_EDGE(filter_mb_mbaff_edgev,  h_loop_filter_luma_mbaff,   0)
AVC_MBAFF_EDGE(filter_mb_mbaff_edgecv, h_loop_filter_chroma_mbaff, 1)
#undef AVC_MBAFF_EDGE
