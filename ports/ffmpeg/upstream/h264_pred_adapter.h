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

static void vive_h264_pred_init(H264PredContext *h, int depth, int chroma)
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
        CHR(D, ALZHEIMER_DC_L0T_PRED8x8, 7); \
        CHR(D, ALZHEIMER_DC_0LT_PRED8x8, 8); \
        CHR(D, ALZHEIMER_DC_L00_PRED8x8, 9); \
        CHR(D, ALZHEIMER_DC_0L0_PRED8x8, 10); \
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
