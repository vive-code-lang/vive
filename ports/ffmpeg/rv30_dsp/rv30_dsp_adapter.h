/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#ifdef VIVE_RV30_DSP_LOCAL
#include VIVE_RV30_DSP_LOCAL
#else
#include "rv30_dsp.h"
#endif

static inline void ff_vive_rv30_block(uint8_t *dst, const uint8_t *src, ptrdiff_t stride,
                                      int side, int x, int y, int avg)
{
    uint8_t scratch[19 * 16 * 2];
    int preceding = x != 2 || y != 2;
    int left = (x != 0) * preceding, top = (y != 0) * preceding;
    int cols = side + left + 2 * (x != 0);
    ptrdiff_t first = -top * stride, last = (side - 1 + 2 * (y != 0)) * stride;
    ptrdiff_t src_low = FFMIN(first, last) - left, dst_end = (side - 1) * stride;
    ptrdiff_t dst_low = FFMIN(0, dst_end);
    av_assert0(vive_rv30_luma(src + src_low, FFABS(last - first) + cols, dst + dst_low,
                             FFABS(dst_end) + side, scratch, sizeof(scratch), -src_low,
                             -dst_low, stride, side, x, y, avg));
}

/* FFmpeg encodes a phase pair in a table with a four-entry row stride. */
#define RV30_PHASES(M, S, A) \
    M(S,A,0,0) M(S,A,1,0) M(S,A,2,0) \
    M(S,A,0,1) M(S,A,1,1) M(S,A,2,1) \
    M(S,A,0,2) M(S,A,1,2) M(S,A,2,2)
#define RV30_BIND(S,A,X,Y) \
static void ff_vive_rv30_##S##_##A##_##X##Y(uint8_t *dst, const uint8_t *src, ptrdiff_t stride) \
{ ff_vive_rv30_block(dst, src, stride, S, X, Y, A); }
RV30_PHASES(RV30_BIND,16,0)
RV30_PHASES(RV30_BIND,16,1)
RV30_PHASES(RV30_BIND,8,0)
RV30_PHASES(RV30_BIND,8,1)
#undef RV30_BIND

static void ff_vive_rv30_luma_init(RV34DSPContext *c)
{
#define RV30_PUT(S,A,X,Y) c->put_pixels_tab[(S) == 8][4 * (Y) + (X)] = ff_vive_rv30_##S##_##A##_##X##Y;
#define RV30_AVG(S,A,X,Y) c->avg_pixels_tab[(S) == 8][4 * (Y) + (X)] = ff_vive_rv30_##S##_##A##_##X##Y;
    RV30_PHASES(RV30_PUT,16,0)
    RV30_PHASES(RV30_PUT,8,0)
    RV30_PHASES(RV30_AVG,16,1)
    RV30_PHASES(RV30_AVG,8,1)
#undef RV30_PUT
#undef RV30_AVG
}
#undef RV30_PHASES
