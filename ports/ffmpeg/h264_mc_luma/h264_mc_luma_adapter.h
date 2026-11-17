/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "h264_mc_luma.h"

/* FFmpeg supplies a valid allocation for each active rectangle. Prediction
 * finishes before destination writes, including for interleaved fields. */
static void vive_qpel(uint8_t *dst, const uint8_t *src, ptrdiff_t stride,
                      int depth, int side, int phase, int avg)
{
    uint8_t prediction[16 * 16 * 2], sums[16 * (16 + 5) * 4];
    const int x = phase & 3, y = phase >> 2, unit = 1 + (depth > 8);
    const int left = 2 * (x != 0), top = 2 * (y != 0);
    const int rows = side + 5 * (y != 0), cols = side + 5 * (x != 0);
    const ptrdiff_t first = -top * stride, last = (rows - 1 - top) * stride;
    const ptrdiff_t bottom = (side - 1) * stride;
    const uint8_t *ref = src + FFMIN(first, last) - left * unit;
    const size_t ref_size = FFMAX(first, last) - FFMIN(first, last) + cols * unit;
    uint8_t *out = dst + FFMIN(0, bottom);
    const size_t out_size = FFMAX(0, bottom) - FFMIN(0, bottom) + side * unit;
    uint64_t pixels;
    av_assert0(vive_h264_qpel_predict(ref, ref_size, prediction, sizeof(prediction),
                                      sums, sizeof(sums), stride, depth, side, x, y, HAVE_BIGENDIAN, &pixels));
    av_assert0(vive_h264_qpel_write(prediction, sizeof(prediction), out, out_size,
                                    stride, depth, side, avg, HAVE_BIGENDIAN, &pixels));
}

/* Qpel callbacks carry no context. Bind the table's depth, role, width and
 * phase at installation, keeping the prediction and averaging code single. */
#define QPEL_PHASES(M, D, W, A) \
    M(D,W,A,0)  M(D,W,A,1)  M(D,W,A,2)  M(D,W,A,3)  \
    M(D,W,A,4)  M(D,W,A,5)  M(D,W,A,6)  M(D,W,A,7)  \
    M(D,W,A,8)  M(D,W,A,9)  M(D,W,A,10) M(D,W,A,11) \
    M(D,W,A,12) M(D,W,A,13) M(D,W,A,14) M(D,W,A,15)
#define QPEL_SIDES(M, D, A) QPEL_PHASES(M,D,16,A) QPEL_PHASES(M,D,8,A) QPEL_PHASES(M,D,4,A)
#define QPEL_DEPTH(M, D) QPEL_SIDES(M,D,0) QPEL_SIDES(M,D,1)
#define QPEL_DECLARE(D,W,A,P) \
static void vive_qpel_ ## D ## _ ## W ## _ ## A ## _ ## P( \
    uint8_t *dst, const uint8_t *src, ptrdiff_t stride) \
{ vive_qpel(dst, src, stride, D, W, P, A); }
#define QPEL_ENTRY(D,W,A,P) vive_qpel_ ## D ## _ ## W ## _ ## A ## _ ## P,

#ifdef VIVE_SNOW_QPEL2
QPEL_PHASES(QPEL_DECLARE,8,2,0)
static const qpel_mc_func vive_snow_qpel2[16] = {QPEL_PHASES(QPEL_ENTRY,8,2,0)};
#else
QPEL_DEPTH(QPEL_DECLARE,8)
QPEL_DEPTH(QPEL_DECLARE,9)
QPEL_DEPTH(QPEL_DECLARE,10)
QPEL_DEPTH(QPEL_DECLARE,12)
QPEL_DEPTH(QPEL_DECLARE,14)

#define QPEL_TABLE(D,A) { { QPEL_PHASES(QPEL_ENTRY,D,16,A) }, \
                          { QPEL_PHASES(QPEL_ENTRY,D,8,A) }, { QPEL_PHASES(QPEL_ENTRY,D,4,A) } }
static void vive_qpel_init(H264QpelContext *c, int depth)
{
#define QPEL_INSTALL(D) case D: { \
    static const H264QpelContext tables = { QPEL_TABLE(D,0), QPEL_TABLE(D,1) }; \
    *c = tables; break; }
    switch (depth) {
    default:
    QPEL_INSTALL(8) QPEL_INSTALL(9) QPEL_INSTALL(10) QPEL_INSTALL(12) QPEL_INSTALL(14)
    }
#undef QPEL_INSTALL
}
#undef QPEL_TABLE
#endif
#undef QPEL_ENTRY
#undef QPEL_DECLARE
#undef QPEL_DEPTH
#undef QPEL_SIDES
#undef QPEL_PHASES
