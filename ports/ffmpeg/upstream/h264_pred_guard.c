/* Test the actual registered pointer signatures against the opt-out context.
 * Only the checked pointer's admitted span is allocated. */
#include "libavcodec/codec_id.h"
#include "libavcodec/h264pred.h"
#include "libavutil/avassert.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "h264_pred_adapter.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t state = 264;
static unsigned rnd(void)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state;
}

static const int slots16[] = {VERT_PRED8x8, HOR_PRED8x8, DC_PRED8x8, PLANE_PRED8x8,
                              LEFT_DC_PRED8x8, TOP_DC_PRED8x8, DC_128_PRED8x8};

static const int slots4[] = {VERT_PRED,HOR_PRED,DC_PRED,-1,LEFT_DC_PRED,TOP_DC_PRED,DC_128_PRED,
                             DIAG_DOWN_LEFT_PRED,DIAG_DOWN_RIGHT_PRED,VERT_RIGHT_PRED,HOR_DOWN_PRED,
                             VERT_LEFT_PRED,HOR_UP_PRED};

static void test_square(H264PredContext *c, H264PredContext *v, int depth, int mode, int stride, int side)
{
    const int unit = 1 + (depth > 8), w = side * unit;
    const int need_top[] = {1,0,1,1,0,1,0,1,1,1,1,1,0};
    const int need_left[] = {0,1,1,1,1,0,0,0,1,1,1,0,1};
    const int corner = mode == 3 || (8 <= mode && mode <= 10);
    /* Enumerate rows and edge samples independently of the adapter's hull. */
    int lo = 0, hi = w - 1;
    for (int row = 0; row < side; ++row) {
        int x = row * stride;
        lo = FFMIN(lo, x - (need_left[mode] ? unit : 0));
        hi = FFMAX(hi, x + w - 1);
    }
    if (need_top[mode]) {
        lo = FFMIN(lo, -stride - (corner ? unit : 0));
        hi = FFMAX(hi, -stride + w - 1);
    }
    size_t n = hi - lo + 1;
    uint8_t *src = malloc(n + 64), *actual = malloc(n), *expected = src;
    while ((uintptr_t)(expected - lo) & 31) ++expected;
    for (size_t i = 0; i < n; i += unit) {
        unsigned u = rnd() & ((1 << depth) - 1);
        expected[i] = u;
        if (unit == 2) expected[i + 1] = u >> 8;
    }
    memcpy(actual, expected, n);
    if (side == 16) {
        c->pred16x16[slots16[mode]](expected - lo, stride);
        v->pred16x16[slots16[mode]](actual - lo, stride);
    } else {
        uint8_t *right = NULL;
        const uint8_t *stock_right = NULL, *vive_right = NULL;
        if (mode == 7 || mode == 11) {
            int alias = -lo - stride + w;
            if (alias >= 0 && alias + 4 * unit <= n && (rnd() & 1)) {
                stock_right = expected + alias;
                vive_right = actual + alias;
            } else {
                right = malloc(4 * unit);
                stock_right = vive_right = right;
            }
            for (int i = 0; right && i < 4 * unit; i += unit) {
                unsigned val = rnd() & ((1U << depth) - 1);
                right[i] = val;
                if (unit == 2) right[i+1] = val >> 8;
            }
        }
        c->pred4x4[slots4[mode]](expected - lo, stock_right, stride);
        v->pred4x4[slots4[mode]](actual - lo, vive_right, stride);
        free(right);
    }
    av_assert0(!memcmp(actual, expected, n));
    free(actual); free(src);
}

/* Upstream's partial-field DC reference can read unavailable neighbors on
 * the way to replacing those cells. Give stock the full padded picture, while
 * the checked view contains only the samples which affect the finished tile. */
static void test_chroma(H264PredContext *c, H264PredContext *v, int d, int h, int mode, int stride)
{
    static const int slots[] = {VERT_PRED8x8,HOR_PRED8x8,DC_PRED8x8,PLANE_PRED8x8,
                                LEFT_DC_PRED8x8,TOP_DC_PRED8x8,DC_128_PRED8x8,
                                ALZHEIMER_DC_L0T_PRED8x8,ALZHEIMER_DC_0LT_PRED8x8,
                                ALZHEIMER_DC_L00_PRED8x8,ALZHEIMER_DC_0L0_PRED8x8};
    int unit = 1 + (d > 8), w = 8*unit, lo = 0, hi = w-1;
    int full_lo = FFMIN(-stride,(h-1)*stride)-unit, full_hi = FFMAX(-stride,(h-1)*stride) + w;
    full_lo = FFMIN(full_lo,-unit);
    full_hi = FFMAX(full_hi,w);
    int top = mode == 0 || mode == 2 || mode == 3 || mode == 5 || mode == 7 || mode == 8;
    for (int y = 0; y < h; ++y) {
        int left = mode == 1 || mode == 2 || mode == 3 || mode == 4 ||
                   (mode == 7 && y < 4) || (mode == 8 && y >= 4) ||
                   (mode == 9 && (y < 4 || y >= 8)) || (mode == 10 && y >= 4);
        lo = FFMIN(lo,y*stride - left*unit);
        hi = FFMAX(hi,y*stride + w-1);
    }
    if (top) {
        lo = FFMIN(lo, -stride-(mode == 3 ? unit : 0));
        hi = FFMAX(hi, -stride+w-1);
    }
    int n = hi-lo+1;
    uint8_t *raw = malloc(full_hi-full_lo+64), *dst = raw - full_lo;
    while ((uintptr_t)dst & 31) dst++;
    uint8_t *actual = malloc(n);
    for (int i = full_lo; i < full_hi; i += unit) {
        unsigned val = rnd() & ((1U<<d)-1);
        dst[i] = val;
        if (unit == 2) dst[i+1] = val>>8;
    }
    memcpy(actual, dst+lo, n);
    c->pred8x8[slots[mode]](dst, stride);
    v->pred8x8[slots[mode]](actual-lo, stride);
    if (memcmp(dst+lo, actual, n)) {
        fprintf(stderr, "chroma compare d=%d h=%d mode=%d stride=%d\n",d,h,mode,stride);
        abort();
    }
    free(actual); free(raw);
}

static void test_luma8(H264PredContext *stock, H264PredContext *view, int depth, int mode,
                       int stride, int tl, int tr)
{
    int unit=1+(depth>8), width=8*unit;
    int top = mode==0 || mode==2 || mode==5 || (7<=mode && mode<=11);
    int left = mode==1 || mode==2 || mode==4 || (8<=mode && mode<=10) || mode==12;
    int corner = ((top || left) && tl) || (8<=mode && mode<=10);
    /* Enumerate the exact caller-usable extent. Give the oracle its normal
     * padded picture, including the rows before and after the tight block. */
    int lo=0, hi=width;
    for(int y=0;y<8;++y) {
        lo=FFMIN(lo,y*stride-(left?unit:0));
        hi=FFMAX(hi,y*stride+width);
    }
    if(top) {
        int count=8+(tr?1:0);
        if(tr && (mode==7 || mode==11)) count=16;
        for(int x=0;x<count;++x) {
            lo=FFMIN(lo,-stride+x*unit);
            hi=FFMAX(hi,-stride+(x+1)*unit);
        }
    }
    if(corner) {
        lo=FFMIN(lo,-stride-unit);
        hi=FFMAX(hi,-stride);
    }
    int all_lo=FFMIN(FFMIN(-stride,7*stride),0)-unit;
    int all_hi=FFMAX(FFMAX(-stride+16*unit,7*stride+width),width);
    uint8_t *raw=malloc(all_hi-all_lo+64), *dst=raw-all_lo;
    while((uintptr_t)dst&31) ++dst;
    uint8_t *actual=malloc(hi-lo);
    for(int at=all_lo;at<all_hi;at+=unit) {
        unsigned v=rnd()&((1U<<depth)-1);
        dst[at]=v;
        if(unit==2) dst[at+1]=v>>8;
    }
    memcpy(actual,dst+lo,hi-lo);
    stock->pred8x8l[slots4[mode]](dst,tl,tr,stride);
    view->pred8x8l[slots4[mode]](actual-lo,tl,tr,stride);
    if(memcmp(actual,dst+lo,hi-lo)) {
        fprintf(stderr,"filtered mismatch depth=%d mode=%d pitch=%d tl=%d tr=%d\n",depth,mode,stride,tl,tr);
        for (int i=0;i<hi-lo;++i) if(actual[i]!=dst[lo+i]) {
            fprintf(stderr,"at relative %d: checked %u stock %u\n",i+lo,actual[i],dst[lo+i]);
            break;
        }
        abort();
    }
    free(actual);free(raw);
}

static int filter_refusals(void)
{
    uint8_t plane[320], scratch[50], entry[320], scratch0[50];
    uint64_t result=UINT64_C(0x12345678);
    for(size_t i=0;i<sizeof(plane);++i) plane[i]=rnd();
    memset(scratch,0xfb,sizeof(scratch));
    memcpy(entry,plane,sizeof(plane)); memcpy(scratch0,scratch,sizeof(scratch));
    /* In the negative-stride case the top edge follows the last output byte. */
#define FILTER_NO(N,T,NT,O,S,D,M,TL,TR) do {                                      \
    av_assert0(!vive_h264_pred_luma8(plane,N,T,NT,O,S,D,M,TL,TR,&result));       \
    av_assert0(result==UINT64_C(0x12345678) && !memcmp(entry,plane,sizeof(plane)) \
               && !memcmp(scratch0,scratch,sizeof(scratch)));                    \
} while(0)
    FILTER_NO(320,scratch,49,48,16,8,8,1,1);
    FILTER_NO(320,plane+1,50,48,16,8,8,1,1);
    FILTER_NO(320,scratch,50,16,16,8,8,0,0);
    FILTER_NO(128,scratch,50,112,-16,8,7,0,1);
    FILTER_NO(136,scratch,50,112,-16,8,0,0,1);
    FILTER_NO(320,scratch,50,48,16,8,3,1,1);
    FILTER_NO(320,scratch,50,48,UINT64_C(0x8000000000000000),8,1,1,1);
#undef FILTER_NO
    return 7;
}

static int refusals(void)
{
    uint8_t p[576], saved[576]; uint64_t out = UINT64_C(0xfeed);
    for (size_t i = 0; i < sizeof(p); ++i) p[i] = (uint8_t)rnd();
    memcpy(saved, p, sizeof(p));
#define NO(N, ORG, S, D, SIDE, MODE) do {                                \
    av_assert0(!vive_h264_pred_square(p, N, ORG, S, D, SIDE, MODE, &out)); \
    av_assert0(out == 0xfeed && !memcmp(p, saved, sizeof(p)));            \
} while (0)
    NO(255, 0, 16, 8, 16, 6);          /* End of final row is missing. */
    NO(256, 0, 16, 8, 16, 0);          /* No top. */
    NO(256, 0, 16, 8, 16, 1);          /* No left. */
    NO(272, 16, 16, 8, 16, 3);         /* Top-left is outside the view. */
    NO(271, 240, -16, 8, 16, 0);        /* Top lies after the final byte. */
    NO(576, 0, INT64_MIN, 8, 16, 6);   /* Signed pitch cannot fit. */
    NO(576, 33, 33, 10, 16, 2);        /* Misaligned high-depth stride. */
    NO(576, 32, 32, 11, 16, 2);
    NO(576, 32, 32, 8, 4, 3);           /* Plane exists only for 16x16. */
#undef NO
    av_assert0(!vive_h264_pred_direction4(p, 20, 4, 4, 8, 8, 0, &out));  /* absent corner */
    av_assert0(!vive_h264_pred_direction4(p, 15, 0, 4, 8, 12, 0, &out)); /* final row short */
    av_assert0(!vive_h264_pred_direction4(p, 576, 32, 32, 8, 13, 0, &out));
    av_assert0(out == 0xfeed && !memcmp(p, saved, sizeof(p)));
    /* Mode 8 first uses the left samples at row four. Make the last
     * one inaccessible in a negative-stride view. Admission precedes painting. */
    av_assert0(!vive_h264_pred_chroma(p, 135, 112, -16, 8, 8, 8, &out));
    av_assert0(!vive_h264_pred_chroma(p, 128, 0, 16, 8, 8, 3, &out));
    av_assert0(!vive_h264_pred_chroma(p, 128, 0, 16, 8, 8, 11, &out));
    av_assert0(out == 0xfeed && !memcmp(p, saved, sizeof(p)));
    return 15;
}

int main(void)
{
    const int depths[] = {8,9,10,12,14}, pitch[] = {-48,-32,-16,16,32,48};
    int comparisons = 0;
    av_force_cpu_flags(0);
    for (int d = 0; d < 5; ++d) {
        H264PredContext stock = {0}, vive = {0};
        ff_h264_pred_init(&stock, AV_CODEC_ID_H264, depths[d], 1);
        vive_h264_pred_init(&vive, depths[d], 1);
        for (int m = 0; m < 7; ++m)
            for (int p = 0; p < 6; ++p)
                for (int r = 0; r < 24; ++r) {
                    test_square(&stock, &vive, depths[d], m, pitch[p] * (1 + (depths[d] > 8)), 16);
                    comparisons++;
                }
        for (int m = 0; m < 13; ++m) {
            if (m == 3) continue;
            for (int p = 0; p < 6; ++p)
                for (int r = 0; r < 24; ++r) {
                    test_square(&stock, &vive, depths[d], m, pitch[p] * (1 + (depths[d] > 8)), 4);
                    comparisons++;
                }
        }
    }
    for (int di = 0; di < 5; ++di) {
        const int d=depths[di], unit=1+(d>8);
        for (int fmt=1; fmt<=2; ++fmt) {
            H264PredContext c={0}, v={0};
            ff_h264_pred_init(&c, AV_CODEC_ID_H264, d, fmt);
            vive_h264_pred_init(&v, d, fmt);
            for (int m=0; m<11; ++m)
                for (int st=-1; st<=1; st+=2)
                    for (int pitch=8; pitch<=32; pitch*=2)
                        for (int r=0; r<12; ++r) {
                            test_chroma(&c,&v,d,8*fmt,m,st*pitch*unit);
                            comparisons++;
                        }
        }
    }
    for (int di=0; di<5; ++di) {
        const int d=depths[di], unit=1+(d>8);
        H264PredContext c={0}, v={0};
        ff_h264_pred_init(&c,AV_CODEC_ID_H264,d,1);
        vive_h264_pred_init(&v,d,1);
        for(int m=0; m<13; ++m) {
            if(m==3) continue;
            for(int flags=0; flags<4; ++flags)
                for(int st=-1; st<=1; st+=2)
                    for(int pitch=8; pitch<=32; pitch*=2)
                        for(int rep=0; rep<8; ++rep) {
                            test_luma8(&c,&v,d,m,st*pitch*unit,flags&1?0x8000:0,flags&2?0x4000:0);
                            ++comparisons;
                        }
        }
    }
    printf("%d independent predictor comparisons and %d untouched refusals\n", comparisons, refusals()+filter_refusals());
}
