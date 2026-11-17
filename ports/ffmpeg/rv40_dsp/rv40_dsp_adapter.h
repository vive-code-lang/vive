/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <string.h>
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#ifdef VIVE_RV40_DSP_LOCAL
#include VIVE_RV40_DSP_LOCAL
#else
#include "rv40_dsp.h"
#endif

typedef struct RV40Span {
    ptrdiff_t low;
    size_t size;
} RV40Span;

static RV40Span rv40_span(ptrdiff_t stride, int width, int rows, int left, int top)
{
    ptrdiff_t delta = (ptrdiff_t)(rows - 1) * stride;
    return (RV40Span){ FFMIN(delta, 0) - top * stride - left, FFABS(delta) + (size_t)width };
}

static void rv40_qpel_block(uint8_t *dst, const uint8_t *src, ptrdiff_t stride,
                            int size, int phase, int avg)
{
    uint64_t left, top, right, bottom;
    uint8_t temp[16 * 21];
    const RV40Span d = rv40_span(stride, size, size, 0, 0);
    av_assert0(vive_rv40_qpel_support(phase, &left, &top, &right, &bottom));
    const RV40Span s = rv40_span(stride, size + left + right, size + top + bottom, left, top);
    av_assert0(vive_rv40_qpel(src + s.low, s.size, dst + d.low, d.size, temp, sizeof(temp),
                             -s.low, -d.low, stride, size, phase, avg));
}

#define RV40_PHASES(M, W, A) \
    M(W,A,0) M(W,A,1) M(W,A,2) M(W,A,3) M(W,A,4) M(W,A,5) M(W,A,6) M(W,A,7) \
    M(W,A,8) M(W,A,9) M(W,A,10) M(W,A,11) M(W,A,12) M(W,A,13) M(W,A,14) M(W,A,15)
#define RV40_QPEL(W,A,P) \
    static void rv40_qpel_##W##_##A##_##P(uint8_t *d, const uint8_t *s, ptrdiff_t p) \
    { rv40_qpel_block(d, s, p, W, P, A); }
RV40_PHASES(RV40_QPEL,16,0)
RV40_PHASES(RV40_QPEL,8,0)
RV40_PHASES(RV40_QPEL,16,1)
RV40_PHASES(RV40_QPEL,8,1)
#undef RV40_QPEL

static void rv40_chroma_block(uint8_t *dst, const uint8_t *src, ptrdiff_t stride,
                              int w, int h, int fx, int fy, int avg)
{
    if (h <= 0)
        return;
    const RV40Span d = rv40_span(stride, w, h, 0, 0);
    const RV40Span s = rv40_span(stride, w + !!fx, h + !!fy, 0, 0);
    av_assert0(vive_rv40_chroma(src + s.low, s.size, dst + d.low, d.size,
                               -s.low, -d.low, stride, w, h, fx, fy, avg));
}

#define RV40_CHROMA(W,A) \
    static void rv40_chroma_##W##_##A(uint8_t *d, const uint8_t *s, ptrdiff_t p, int h, int x, int y) \
    { rv40_chroma_block(d, s, p, W, h, x, y, A); }
RV40_CHROMA(8,0)
RV40_CHROMA(4,0)
RV40_CHROMA(8,1)
RV40_CHROMA(4,1)
#undef RV40_CHROMA

#define RV40_WEIGHT(W,S) \
    static void rv40_weight_##W##_##S(uint8_t *d, uint8_t *a, uint8_t *b, int w1, int w2, ptrdiff_t p) \
    { \
        RV40Span s = rv40_span(p, W, W, 0, 0); \
        av_assert0(vive_rv40_weight(a+s.low, s.size, b+s.low, s.size, d+s.low, s.size, \
                                   -s.low, p, W, w1, w2, S)); \
    }
RV40_WEIGHT(16,0)
RV40_WEIGHT(8,0)
RV40_WEIGHT(16,1)
RV40_WEIGHT(8,1)
#undef RV40_WEIGHT

static void rv40_install_mc(RV34DSPContext *c)
{
#define RV40_ENTRY(W,A,P) rv40_qpel_##W##_##A##_##P,
    static const qpel_mc_func kernels[2][2][16] = {
        { { RV40_PHASES(RV40_ENTRY,16,0) }, { RV40_PHASES(RV40_ENTRY,8,0) } },
        { { RV40_PHASES(RV40_ENTRY,16,1) }, { RV40_PHASES(RV40_ENTRY,8,1) } }
    };
#undef RV40_ENTRY
#undef RV40_PHASES
    memcpy(c->put_pixels_tab, kernels[0], sizeof(c->put_pixels_tab));
    memcpy(c->avg_pixels_tab, kernels[1], sizeof(c->avg_pixels_tab));
    c->put_chroma_pixels_tab[0] = rv40_chroma_8_0;
    c->put_chroma_pixels_tab[1] = rv40_chroma_4_0;
    c->avg_chroma_pixels_tab[0] = rv40_chroma_8_1;
    c->avg_chroma_pixels_tab[1] = rv40_chroma_4_1;
    c->rv40_weight_pixels_tab[0][0] = rv40_weight_16_0;
    c->rv40_weight_pixels_tab[0][1] = rv40_weight_8_0;
    c->rv40_weight_pixels_tab[1][0] = rv40_weight_16_1;
    c->rv40_weight_pixels_tab[1][1] = rv40_weight_8_1;
}

#include "rv40_filter_adapter.h"
