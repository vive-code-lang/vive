#include "h264_pred.h"
#include "libavutil/intreadwrite.h"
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
        /* Preserve the four samples' byte sequence in the low lanes. The
         * pointer may refer to the plane or to a separate four-sample edge. */
        if (mode == 7 || mode == 11)
            packed = unit == 1 ? AV_RL32(right) : AV_RL64(right);
        av_assert0(vive_h264_pred_direction4(dst + lo, (size_t)(hi - lo), (uint64_t)-lo,
                                            (uint64_t)stride, depth, mode, packed, &samples));
    }
}

/* Chroma field-edge modes may use only some bands of four left samples.
 * The first or last physical row may therefore have no left neighbor. */
static void vive_chroma_prediction(uint8_t *dst, ptrdiff_t stride, unsigned depth,
                                   unsigned height, unsigned mode)
{
    static const uint8_t top[] = {1,0,1,1,0,1,0,1,1,0,0};
    static const uint8_t left_bands[] = {0,15,15,15,15,0,0,1,14,13,14};
    const ptrdiff_t unit = 1 + (depth > 8), width = 8 * unit, last = (height - 1) * stride;
    ptrdiff_t lo = FFMIN(0, last), hi = FFMAX(0, last) + width;
    for (unsigned b = 0; b < height / 4; ++b) {
        if (left_bands[mode] & (1 << b)) {
            ptrdiff_t start = (4 * b) * stride, end = (4 * b + 3) * stride;
            lo = FFMIN(lo, FFMIN(start, end) - unit);
        }
    }
    if (top[mode]) {
        lo = FFMIN(lo, -stride - (mode == 3 ? unit : 0));
        hi = FFMAX(hi, -stride + width);
    }
    uint64_t samples;
    av_assert0(vive_h264_pred_chroma(dst + lo, (size_t)(hi - lo), (uint64_t)-lo,
                                    (uint64_t)stride, depth, height, mode, &samples));
}

/* pred8x8l receives availability flags, not a top-right pointer. FFmpeg gives
 * filtered predictors a real extra top edge only when the flag is set. */
static void vive_filtered_span(int tl, int tr, ptrdiff_t stride, unsigned depth, unsigned mode,
                               ptrdiff_t *low, ptrdiff_t *high)
{
    static const uint8_t edges[] = {1,2,3,0,2,1,0,1,7,7,7,1,2};
    const unsigned mask = edges[mode];
    const ptrdiff_t unit = 1 + (depth > 8), width = 8 * unit;
    ptrdiff_t last = 7 * stride, lo = FFMIN(0, last), hi = FFMAX(0, last) + width;
    if (mask & 2)
        lo -= unit;
    if (mask & 1) {
        const int count = !tr ? 8 : (mode == 7 || mode == 11 ? 16 : 9);
        lo = FFMIN(lo, -stride);
        hi = FFMAX(hi, -stride + count * unit);
    }
    if (((mask & 3) && tl) || (mask & 4)) {
        lo = FFMIN(lo, -stride-unit);
        hi = FFMAX(hi, -stride);
    }
    *low = lo;
    *high = hi;
}

static void vive_luma8_prediction(uint8_t *dst, int tl, int tr, ptrdiff_t stride,
                                  unsigned depth, unsigned mode)
{
    ptrdiff_t lo, hi;
    vive_filtered_span(tl, tr, stride, depth, mode, &lo, &hi);
    uint8_t scratch[50];
    uint64_t samples;
    av_assert0(vive_h264_pred_luma8(dst + lo, (size_t)(hi-lo), scratch, sizeof(scratch),
                                   (uint64_t)-lo, (uint64_t)stride, depth, mode, tl, tr, &samples));
}

/* The checked producer owns recurrence and coefficient clearing. Only stack
 * workspace and the two spans are constructed here. */
static void vive_lossless_span(ptrdiff_t offset, ptrdiff_t stride, ptrdiff_t unit,
                               ptrdiff_t side, unsigned mode, ptrdiff_t *lo, ptrdiff_t *hi)
{
    ptrdiff_t last=offset+(side-1)*stride, first=offset;
    *lo=FFMIN(*lo,FFMIN(first,last)-(mode==1 ? unit : 0));
    *hi=FFMAX(*hi,FFMAX(first,last)+side*unit);
    if(mode==0) {
        *lo=FFMIN(*lo,first-stride);
        *hi=FFMAX(*hi,first-stride+side*unit);
    }
}

static void vive_lossless_tile(uint8_t *dst, int16_t *block, ptrdiff_t stride, unsigned depth,
                               unsigned side, unsigned mode, int filtered, int tl, int tr)
{
    unsigned unit=1+(depth>8);
    ptrdiff_t lo=0, hi=0;
    uint8_t scratch[50];
    uint64_t out;
    if(filtered)
        vive_filtered_span(tl,tr,stride,depth,mode,&lo,&hi);
    else
        vive_lossless_span(0,stride,unit,side,mode,&lo,&hi);
    av_assert0(vive_h264_pred_add(dst+lo,(size_t)(hi-lo),(uint8_t *)block,side*side*unit*2,
                                 scratch,sizeof(scratch),(uint64_t)-lo,(uint64_t)stride,
                                 depth,side,mode,filtered,tl,tr,&out));
}

static void vive_lossless_group(uint8_t *dst, const int *offsets, int16_t *block,
                                ptrdiff_t stride, unsigned depth, unsigned count, unsigned mode)
{
    unsigned unit=1+(depth>8), entries=count==8 ? 12 : count;
    ptrdiff_t lo=0, hi=0;
    uint64_t out;
    for(unsigned i=0;i<count;i++)
        vive_lossless_span(offsets[i+(count==8 && i>=4 ? 4 : 0)],stride,unit,4,mode,&lo,&hi);
    av_assert0(vive_h264_pred_add_group(dst+lo,(size_t)(hi-lo),(uint8_t *)block,count*16*unit*2,
                                        (const uint8_t *)offsets,entries*sizeof(*offsets),(uint64_t)-lo,
                                        (uint64_t)stride,depth,count,mode,&out));
}

#define VIVE_TILE(D,S,M)                                                      \
static void vive_tile_ ## D ## _ ## S ## _ ## M(uint8_t *d, int16_t *b, ptrdiff_t s) \
{ vive_lossless_tile(d,b,s,D,S,M,0,0,0); }
#define VIVE_FILTER_ADD(D,M)                                                    \
static void vive_fa_ ## D ## _ ## M(uint8_t *d,int16_t *b,int l,int r,ptrdiff_t s) \
{ vive_lossless_tile(d,b,s,D,8,M,1,l,r); }
#define VIVE_GROUP_ADD(D,N,M)                                                 \
static void vive_ga_ ## D ## _ ## N ## _ ## M(uint8_t *d,const int *o,int16_t *b,ptrdiff_t s) \
{ vive_lossless_group(d,o,b,s,D,N,M); }
#define VIVE_ADDS(D,M) VIVE_TILE(D,4,M) VIVE_TILE(D,8,M) VIVE_FILTER_ADD(D,M) \
                       VIVE_GROUP_ADD(D,4,M) VIVE_GROUP_ADD(D,8,M) VIVE_GROUP_ADD(D,16,M)

#define VIVE_FL(D,M) \
static void vive_fl_ ## D ## _ ## M(uint8_t *d, int tl, int tr, ptrdiff_t s) \
{ vive_luma8_prediction(d, tl, tr, s, D, M); }
#define VIVE_FL_MODES(D)                                                        \
    VIVE_FL(D,0) VIVE_FL(D,1) VIVE_FL(D,2) VIVE_FL(D,4) VIVE_FL(D,5) VIVE_FL(D,6) \
    VIVE_FL(D,7) VIVE_FL(D,8) VIVE_FL(D,9) VIVE_FL(D,10) VIVE_FL(D,11) VIVE_FL(D,12)

#define VIVE_PRED16(D, MODE)                                                       \
static void vive_pred16_ ## D ## _ ## MODE(uint8_t *d, ptrdiff_t s)                \
{ vive_predict(d, NULL, s, D, 16, MODE); }
#define VIVE_PRED4(D, MODE)                                                         \
static void vive_pred4_ ## D ## _ ## MODE(uint8_t *d, const uint8_t *right, ptrdiff_t s) \
{ vive_predict(d, right, s, D, 4, MODE); }
#define VIVE_CHR(D, H, M)                                                         \
static void vive_chr_ ## D ## _ ## H ## _ ## M(uint8_t *d, ptrdiff_t s)            \
{ vive_chroma_prediction(d, s, D, H, M); }
#define VIVE_CHROMA_MODES(D,H)                                         \
    VIVE_CHR(D,H,0) VIVE_CHR(D,H,1) VIVE_CHR(D,H,2) VIVE_CHR(D,H,3)     \
    VIVE_CHR(D,H,4) VIVE_CHR(D,H,5) VIVE_CHR(D,H,6) VIVE_CHR(D,H,7)     \
    VIVE_CHR(D,H,8) VIVE_CHR(D,H,9) VIVE_CHR(D,H,10)
#define VIVE_PRED_DEPTH(D)                     \
    VIVE_PRED16(D, 0) VIVE_PRED16(D, 1)        \
    VIVE_PRED16(D, 2) VIVE_PRED16(D, 3)        \
    VIVE_PRED16(D, 4) VIVE_PRED16(D, 5) VIVE_PRED16(D, 6) \
    VIVE_PRED4(D, 0) VIVE_PRED4(D, 1) VIVE_PRED4(D, 2)     \
    VIVE_PRED4(D, 4) VIVE_PRED4(D, 5) VIVE_PRED4(D, 6)     \
    VIVE_PRED4(D, 7) VIVE_PRED4(D, 8) VIVE_PRED4(D, 9)     \
    VIVE_PRED4(D, 10) VIVE_PRED4(D, 11) VIVE_PRED4(D, 12)  \
    VIVE_CHROMA_MODES(D,8) VIVE_CHROMA_MODES(D,16) VIVE_FL_MODES(D) VIVE_ADDS(D,0) VIVE_ADDS(D,1)
VIVE_PRED_DEPTH(8)
VIVE_PRED_DEPTH(9)
VIVE_PRED_DEPTH(10)
VIVE_PRED_DEPTH(12)
VIVE_PRED_DEPTH(14)

static void vive_h264_pred_base(H264PredContext *h, int codec, int depth, int chroma)
{
#define ADD(D,SLOT,GROUP,M)                                                      \
    h->pred4x4_add[SLOT]=vive_tile_ ## D ## _4_ ## M;                            \
    h->pred8x8l_add[SLOT]=vive_tile_ ## D ## _8_ ## M;                          \
    h->pred8x8l_filter_add[SLOT]=vive_fa_ ## D ## _ ## M;                        \
    h->pred8x8_add[GROUP]=chroma<=1 ? vive_ga_ ## D ## _4_ ## M : vive_ga_ ## D ## _8_ ## M; \
    h->pred16x16_add[GROUP]=vive_ga_ ## D ## _16_ ## M
#define FL(D,SLOT,M) h->pred8x8l[SLOT] = vive_fl_ ## D ## _ ## M
#define CHR(D,SLOT,M) h->pred8x8[SLOT] = chroma <= 1 ? vive_chr_ ## D ## _8_ ## M : vive_chr_ ## D ## _16_ ## M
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
        if (D != 8 || codec != AV_CODEC_ID_VP8) \
            h->pred4x4[DC_128_PRED] = vive_pred4_ ## D ## _6; \
        h->pred4x4[DIAG_DOWN_LEFT_PRED] = vive_pred4_ ## D ## _7; \
        h->pred4x4[DIAG_DOWN_RIGHT_PRED] = vive_pred4_ ## D ## _8; \
        h->pred4x4[VERT_RIGHT_PRED] = vive_pred4_ ## D ## _9; \
        h->pred4x4[HOR_DOWN_PRED] = vive_pred4_ ## D ## _10; \
        h->pred4x4[VERT_LEFT_PRED] = vive_pred4_ ## D ## _11; \
        h->pred4x4[HOR_UP_PRED] = vive_pred4_ ## D ## _12; \
        CHR(D, VERT_PRED8x8, 0); \
        CHR(D, HOR_PRED8x8, 1); \
        CHR(D, DC_PRED8x8, 2); \
        CHR(D, PLANE_PRED8x8, 3); \
        CHR(D, LEFT_DC_PRED8x8, 4); \
        CHR(D, TOP_DC_PRED8x8, 5); \
        CHR(D, DC_128_PRED8x8, 6); \
        if (D != 8 || (codec != AV_CODEC_ID_RV40 && codec != AV_CODEC_ID_VP7 && codec != AV_CODEC_ID_VP8)) { \
            CHR(D, ALZHEIMER_DC_L0T_PRED8x8, 7); \
            CHR(D, ALZHEIMER_DC_0LT_PRED8x8, 8); \
            CHR(D, ALZHEIMER_DC_L00_PRED8x8, 9); \
            CHR(D, ALZHEIMER_DC_0L0_PRED8x8, 10); \
        } \
        FL(D, VERT_PRED, 0); \
        FL(D, HOR_PRED, 1); \
        FL(D, DC_PRED, 2); \
        FL(D, LEFT_DC_PRED, 4); \
        FL(D, TOP_DC_PRED, 5); \
        FL(D, DC_128_PRED, 6); \
        FL(D, DIAG_DOWN_LEFT_PRED, 7); \
        FL(D, DIAG_DOWN_RIGHT_PRED, 8); \
        FL(D, VERT_RIGHT_PRED, 9); \
        FL(D, HOR_DOWN_PRED, 10); \
        FL(D, VERT_LEFT_PRED, 11); \
        FL(D, HOR_UP_PRED, 12); \
        ADD(D,VERT_PRED,VERT_PRED8x8,0); \
        ADD(D,HOR_PRED,HOR_PRED8x8,1); \
        break
    switch (depth) {
        INSTALL(8);
        INSTALL(9);
        INSTALL(10);
        INSTALL(12);
        INSTALL(14);
    }
#undef INSTALL
#undef CHR
#undef FL
#undef ADD
}
#undef VIVE_ADDS
#undef VIVE_GROUP_ADD
#undef VIVE_FILTER_ADD
#undef VIVE_TILE
#undef VIVE_FL_MODES
#undef VIVE_FL
#undef VIVE_CHROMA_MODES
#undef VIVE_CHR
#undef VIVE_PRED_DEPTH
#undef VIVE_PRED4
#undef VIVE_PRED16

/* Byte layout of FFmpeg's 8-bit codec-specific predictors. The mode
 * selects the filter in Surface. This table describes only its input edges. */
enum ViveCodecPrediction {
    VIVE_SVQ_DIAG, VIVE_RV_DIAG, VIVE_RV_DIAG_SHORT, VIVE_RV_VL, VIVE_RV_VL_SHORT,
    VIVE_RV_HU, VIVE_RV_HU_SHORT, VIVE_VP_VERT, VIVE_VP_HOR, VIVE_VP_VL,
    VIVE_TRUE_MOTION, VIVE_DC_127, VIVE_DC_129, VIVE_DC_BOTH, VIVE_DC_LEFT,
    VIVE_DC_TOP, VIVE_SVQ_PLANE, VIVE_RV_PLANE,
};

static void vive_codec_prediction(uint8_t *dst, const uint8_t *right, ptrdiff_t stride,
                                  unsigned side, enum ViveCodecPrediction mode)
{
    enum { SIDE = 255 };
    static const struct { uint8_t top, left, right, corner; } edges[] = {
        [VIVE_SVQ_DIAG]      = {1,4,0,0},
        [VIVE_RV_DIAG]       = {1,8,4,0}, [VIVE_RV_DIAG_SHORT] = {1,4,4,0},
        [VIVE_RV_VL]         = {1,5,3,0}, [VIVE_RV_VL_SHORT]   = {1,4,3,0},
        [VIVE_RV_HU]         = {1,7,4,0}, [VIVE_RV_HU_SHORT]   = {1,4,4,0},
        [VIVE_VP_VERT]       = {1,0,1,1}, [VIVE_VP_HOR]        = {0,4,0,1},
        [VIVE_VP_VL]         = {1,0,4,0}, [VIVE_TRUE_MOTION]   = {1,SIDE,0,1},
        [VIVE_DC_BOTH]       = {1,8,0,0}, [VIVE_DC_LEFT]       = {0,8,0,0},
        [VIVE_DC_TOP]        = {1,0,0,0},
        [VIVE_SVQ_PLANE]     = {1,16,0,1}, [VIVE_RV_PLANE]     = {1,16,0,1},
    };
    ptrdiff_t last = (side - 1) * stride, lo = FFMIN(0, last), hi = FFMAX(0, last) + side;
    const unsigned left = edges[mode].left == SIDE ? side : edges[mode].left;
    if (left) {
        last = (left - 1) * stride;
        lo = FFMIN(lo, FFMIN(0, last) - 1);
        hi = FFMAX(hi, last);
    }
    if (edges[mode].top || edges[mode].corner) {
        lo = FFMIN(lo, -stride - edges[mode].corner);
        hi = FFMAX(hi, -stride + (edges[mode].top ? side : 0));
    }
    uint8_t saved[4];
    if (edges[mode].right)
        memcpy(saved, right, edges[mode].right);
    uint64_t written;
    av_assert0(vive_h264_pred_codec(dst + lo, (size_t)(hi - lo), saved, edges[mode].right,
                                   (uint64_t)-lo, (uint64_t)stride, side, mode, &written));
}

#define CODEC4(M) static void vive_pred4_##M(uint8_t *d, const uint8_t *r, ptrdiff_t s) \
    { vive_codec_prediction(d, r, s, 4, M); }
#define CODECSQUARE(S,M) static void vive_pred##S##_##M(uint8_t *d, ptrdiff_t s) \
    { vive_codec_prediction(d, NULL, s, S, M); }
CODEC4(VIVE_SVQ_DIAG) CODEC4(VIVE_RV_DIAG) CODEC4(VIVE_RV_DIAG_SHORT)
CODEC4(VIVE_RV_VL) CODEC4(VIVE_RV_VL_SHORT) CODEC4(VIVE_RV_HU) CODEC4(VIVE_RV_HU_SHORT)
CODEC4(VIVE_VP_VERT) CODEC4(VIVE_VP_HOR) CODEC4(VIVE_VP_VL)
CODEC4(VIVE_TRUE_MOTION) CODEC4(VIVE_DC_127) CODEC4(VIVE_DC_129)
CODECSQUARE(8,VIVE_TRUE_MOTION) CODECSQUARE(8,VIVE_DC_127) CODECSQUARE(8,VIVE_DC_129)
CODECSQUARE(8,VIVE_DC_BOTH) CODECSQUARE(8,VIVE_DC_LEFT) CODECSQUARE(8,VIVE_DC_TOP)
CODECSQUARE(16,VIVE_TRUE_MOTION) CODECSQUARE(16,VIVE_DC_127) CODECSQUARE(16,VIVE_DC_129)
CODECSQUARE(16,VIVE_SVQ_PLANE) CODECSQUARE(16,VIVE_RV_PLANE)
#undef CODEC4
#undef CODECSQUARE

static void vive_h264_pred_init_codec(H264PredContext *h, int codec, int depth, int chroma)
{
    vive_h264_pred_base(h, codec, FFMAX(8, depth), chroma);
    if (depth > 8)
        return;
    if (codec == AV_CODEC_ID_SVQ3) {
        h->pred4x4[DIAG_DOWN_LEFT_PRED] = vive_pred4_VIVE_SVQ_DIAG;
        h->pred16x16[PLANE_PRED8x8] = vive_pred16_VIVE_SVQ_PLANE;
    }
    if (codec == AV_CODEC_ID_RV40 || codec == AV_CODEC_ID_VP7 || codec == AV_CODEC_ID_VP8) {
        h->pred8x8[DC_PRED8x8] = vive_pred8_VIVE_DC_BOTH;
        h->pred8x8[LEFT_DC_PRED8x8] = vive_pred8_VIVE_DC_LEFT;
        h->pred8x8[TOP_DC_PRED8x8] = vive_pred8_VIVE_DC_TOP;
    }
    if (codec == AV_CODEC_ID_RV40) {
        h->pred4x4[DIAG_DOWN_LEFT_PRED] = vive_pred4_VIVE_RV_DIAG;
        h->pred4x4[DIAG_DOWN_LEFT_PRED_RV40_NODOWN] = vive_pred4_VIVE_RV_DIAG_SHORT;
        h->pred4x4[VERT_LEFT_PRED] = vive_pred4_VIVE_RV_VL;
        h->pred4x4[VERT_LEFT_PRED_RV40_NODOWN] = vive_pred4_VIVE_RV_VL_SHORT;
        h->pred4x4[HOR_UP_PRED] = vive_pred4_VIVE_RV_HU;
        h->pred4x4[HOR_UP_PRED_RV40_NODOWN] = vive_pred4_VIVE_RV_HU_SHORT;
        h->pred16x16[PLANE_PRED8x8] = vive_pred16_VIVE_RV_PLANE;
    }
    if (codec == AV_CODEC_ID_VP7 || codec == AV_CODEC_ID_VP8) {
        h->pred4x4[VERT_PRED] = vive_pred4_VIVE_VP_VERT;
        h->pred4x4[HOR_PRED] = vive_pred4_VIVE_VP_HOR;
        h->pred4x4[VERT_LEFT_PRED] = vive_pred4_VIVE_VP_VL;
        h->pred4x4[TM_VP8_PRED] = vive_pred4_VIVE_TRUE_MOTION;
        h->pred4x4[VERT_VP8_PRED] = vive_pred4_8_0;
        h->pred4x4[HOR_VP8_PRED] = vive_pred4_8_1;
        h->pred4x4[DC_127_PRED] = vive_pred4_VIVE_DC_127;
        h->pred4x4[DC_129_PRED] = vive_pred4_VIVE_DC_129;
        h->pred8x8[PLANE_PRED8x8] = vive_pred8_VIVE_TRUE_MOTION;
        h->pred8x8[DC_127_PRED8x8] = vive_pred8_VIVE_DC_127;
        h->pred8x8[DC_129_PRED8x8] = vive_pred8_VIVE_DC_129;
        h->pred16x16[PLANE_PRED8x8] = vive_pred16_VIVE_TRUE_MOTION;
        h->pred16x16[DC_127_PRED8x8] = vive_pred16_VIVE_DC_127;
        h->pred16x16[DC_129_PRED8x8] = vive_pred16_VIVE_DC_129;
    }
}
