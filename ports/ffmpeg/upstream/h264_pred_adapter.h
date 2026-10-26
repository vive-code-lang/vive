#include "h264_pred.h"
#include <string.h>

/* Describe the plane from its lowest addressed byte. Unavailable neighbors
 * do not contribute to the span, including the top-left of ordinary DC. */
static void vive_predict(uint8_t *dst, const uint8_t *right,
                         ptrdiff_t stride, unsigned depth, unsigned side, unsigned mode)
{
    /* top, left, corner; mode numbering belongs to the checked port. */
    static const uint8_t neighbors[] = {1,2,3,7,2,1,0,1,7,7,7,1,2};
    const unsigned edges = neighbors[mode];
    const ptrdiff_t unit = 1 + (depth > 8), width = side * unit;
    const ptrdiff_t last = (side - 1) * stride;
    ptrdiff_t lo = FFMIN(0, last), hi = FFMAX(0, last) + width;
    if (edges & 2)
        lo -= unit;
    if (edges & 1) {
        lo = FFMIN(lo, -stride - ((edges & 4) ? unit : 0));
        hi = FFMAX(hi, -stride + width);
    }
    uint64_t samples;
    if (mode < 7) {
        av_assert0(vive_h264_pred_square(dst + lo, (size_t)(hi - lo), (uint64_t)-lo,
                                        (uint64_t)stride, depth, side, mode, &samples));
    } else {
        uint64_t packed = 0;
        /* FFmpeg may supply a separate four-sample fallback or a pointer into
         * the plane. Copy its native bytes once before borrowing the plane. */
        if (mode == 7 || mode == 11)
            (memcpy)(&packed, right, 4 * unit);
        av_assert0(vive_h264_pred_direction4(dst + lo, (size_t)(hi - lo), (uint64_t)-lo,
                                            (uint64_t)stride, depth, mode, packed, &samples));
    }
}

#define VIVE_PRED16(D, MODE)                                                       \
static void vive_pred16_ ## D ## _ ## MODE(uint8_t *d, ptrdiff_t s)                \
{ vive_predict(d, NULL, s, D, 16, MODE); }
#define VIVE_PRED4(D, MODE)                                                         \
static void vive_pred4_ ## D ## _ ## MODE(uint8_t *d, const uint8_t *right, ptrdiff_t s) \
{ vive_predict(d, right, s, D, 4, MODE); }
#define VIVE_PRED_DEPTH(D)                     \
    VIVE_PRED16(D, 0) VIVE_PRED16(D, 1)        \
    VIVE_PRED16(D, 2) VIVE_PRED16(D, 3)        \
    VIVE_PRED16(D, 4) VIVE_PRED16(D, 5) VIVE_PRED16(D, 6) \
    VIVE_PRED4(D, 0) VIVE_PRED4(D, 1) VIVE_PRED4(D, 2)     \
    VIVE_PRED4(D, 4) VIVE_PRED4(D, 5) VIVE_PRED4(D, 6)     \
    VIVE_PRED4(D, 7) VIVE_PRED4(D, 8) VIVE_PRED4(D, 9)     \
    VIVE_PRED4(D, 10) VIVE_PRED4(D, 11) VIVE_PRED4(D, 12)
VIVE_PRED_DEPTH(8)
VIVE_PRED_DEPTH(9)
VIVE_PRED_DEPTH(10)
VIVE_PRED_DEPTH(12)
VIVE_PRED_DEPTH(14)

static void vive_h264_pred_init(H264PredContext *h, int depth)
{
#define INSTALL(D)                                                             \
    case D:                                                                    \
        h->pred16x16[VERT_PRED8x8] = vive_pred16_ ## D ## _0;                  \
        h->pred16x16[HOR_PRED8x8] = vive_pred16_ ## D ## _1;                   \
        h->pred16x16[DC_PRED8x8] = vive_pred16_ ## D ## _2;                    \
        h->pred16x16[PLANE_PRED8x8] = vive_pred16_ ## D ## _3;                 \
        h->pred16x16[LEFT_DC_PRED8x8] = vive_pred16_ ## D ## _4;               \
        h->pred16x16[TOP_DC_PRED8x8] = vive_pred16_ ## D ## _5;                \
        h->pred16x16[DC_128_PRED8x8] = vive_pred16_ ## D ## _6;                \
        h->pred4x4[VERT_PRED] = vive_pred4_ ## D ## _0; \
        h->pred4x4[HOR_PRED] = vive_pred4_ ## D ## _1; \
        h->pred4x4[DC_PRED] = vive_pred4_ ## D ## _2; \
        h->pred4x4[LEFT_DC_PRED] = vive_pred4_ ## D ## _4; \
        h->pred4x4[TOP_DC_PRED] = vive_pred4_ ## D ## _5; \
        h->pred4x4[DC_128_PRED] = vive_pred4_ ## D ## _6; \
        h->pred4x4[DIAG_DOWN_LEFT_PRED] = vive_pred4_ ## D ## _7; \
        h->pred4x4[DIAG_DOWN_RIGHT_PRED] = vive_pred4_ ## D ## _8; \
        h->pred4x4[VERT_RIGHT_PRED] = vive_pred4_ ## D ## _9; \
        h->pred4x4[HOR_DOWN_PRED] = vive_pred4_ ## D ## _10; \
        h->pred4x4[VERT_LEFT_PRED] = vive_pred4_ ## D ## _11; \
        h->pred4x4[HOR_UP_PRED] = vive_pred4_ ## D ## _12; \
        break
    switch (depth) {
        INSTALL(8);
        INSTALL(9);
        INSTALL(10);
        INSTALL(12);
        INSTALL(14);
    }
#undef INSTALL
}
#undef VIVE_PRED_DEPTH
#undef VIVE_PRED4
#undef VIVE_PRED16
