/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#ifdef VIVE_TPEL_LOCAL
#include VIVE_TPEL_LOCAL
#else
#include "tpel_vive.h"
#endif

static void tpel_block(uint8_t *dst, const uint8_t *src, int stride, int w, int h, int dx, int dy, int avg)
{
    ptrdiff_t source_last = (ptrdiff_t)(h - 1 + !!dy) * stride, dest_last = (ptrdiff_t)(h - 1) * stride;
    ptrdiff_t source_first = FFMIN(0, source_last), dest_first = FFMIN(0, dest_last);
    av_assert0(vive_tpel_predict(src + source_first, FFABS(source_last) + w + !!dx,
                                 dst + dest_first, FFABS(dest_last) + w, -source_first, -dest_first,
                                 stride, w, h, dx, dy, avg));
}

#define TPEL_PHASES(M) M(0,0) M(1,0) M(2,0) M(0,1) M(1,1) M(2,1) M(0,2) M(1,2) M(2,2)
#define TPEL_BIND(X,Y) \
static void tpel_put_##X##Y(uint8_t *d, const uint8_t *s, int stride, int w, int h) \
{ tpel_block(d, s, stride, w, h, X, Y, 0); } \
static void tpel_avg_##X##Y(uint8_t *d, const uint8_t *s, int stride, int w, int h) \
{ tpel_block(d, s, stride, w, h, X, Y, 1); }
TPEL_PHASES(TPEL_BIND)
#undef TPEL_BIND

av_cold void ff_tpeldsp_init(TpelDSPContext *c)
{
#define TPEL_SET(X,Y) c->put_tpel_pixels_tab[4 * (Y) + (X)] = tpel_put_##X##Y; \
                      c->avg_tpel_pixels_tab[4 * (Y) + (X)] = tpel_avg_##X##Y;
    TPEL_PHASES(TPEL_SET)
#undef TPEL_SET
}
#undef TPEL_PHASES
