/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavcodec/videodsp.h"
#include "libavcodec/vvc/inter.h"
#include "libavcodec/vvc/refs.h"

typedef void Refine(VVCLocalContext *, MvField *, MvField *, int *, const VVCFrame *, const VVCFrame *,
                    int, int, int, int);
typedef void Store(VVCFrameContext *, int, int, int, int, const MvField *);
Refine vdm_stock_refine, vdm_checked_refine;
Store vdm_stock_store, vdm_checked_store;

enum { SIDE = 128, GRID = SIDE / MIN_PU_SIZE };
typedef struct Calls {
    MvField original, result, grid[GRID * GRID];
    int optical, n_sad, x[25], y[25], n_samples;
    int sample[2][7];
} Calls;
static Calls *trace;
static VVCLocalContext lc;
static VVCFrameContext fc;
static SliceContext sc;
static H266RawSliceHeader sh;
static VVCSPS sps;
static VVCPPS pps;
static H266RawPPS rpps;
static VVCFrame refs[2], output;
static AVFrame frames[2];
static uint8_t samples[2][SIDE * SIDE];
static int sad[25];

static int cost(const int16_t *a, const int16_t *b, int x, int y, int w, int h)
{
    av_assert0(trace->n_sad < 25);
    trace->x[trace->n_sad] = x;
    trace->y[trace->n_sad++] = y;
    return sad[y * 5 + x];
}

static void capture(int variant, int16_t *dst, const uint8_t *src, ptrdiff_t stride, int h, int fx, int fy, int w)
{
    int list = dst == lc.tmp1;
    int *v = trace->sample[trace->n_samples++];
    v[0] = variant; v[1] = src - samples[list]; v[2] = stride; v[3] = w; v[4] = h; v[5] = fx; v[6] = fy;
}
#define VDM_SAMPLE(n) static void sample_##n(int16_t *d,const uint8_t *s,ptrdiff_t p,int h,intptr_t x,intptr_t y,int w) \
    { capture(n,d,s,p,h,x,y,w); }
VDM_SAMPLE(0) VDM_SAMPLE(1) VDM_SAMPLE(2) VDM_SAMPLE(3)

static void run(Calls *out, Refine refine, Store store, int seed)
{
    int x = 24 + seed % 8, y = 24 + seed % 16, w = 8 << (seed & 1), h = 8 << ((seed >> 1) & 1);
    memset(out, 0, sizeof(*out));
    memset(out->grid, 0x38, sizeof(out->grid));
    trace = out;
    output.tab_dmvr_mvf = out->grid;
    out->optical = !!(seed & 1);
    out->result = (MvField){ .mv = {{(seed * 13) % 223 - 97, (seed * 7) % 239 - 111},
                                      {(seed * 29) % 241 - 105, (seed * 31) % 251 - 119}},
                             .ref_idx = {1,2}, .pred_flag = PF_BI };
    refine(&lc, &out->result, &out->original, &out->optical, &refs[0], &refs[1], x, y, w, h);
    store(&fc, x, y, w, h, &out->result);
}

int main(void)
{
    static Calls stock, checked;
    lc.fc = &fc; lc.sc = &sc; sc.sh.r = &sh;
    fc.ps.sps = &sps; fc.ps.pps = &pps; fc.ref = &output; pps.r = &rpps;
    sps.min_cb_log2_size_y = 2; pps.min_pu_width = GRID;
    pps.width = pps.height = pps.subpic_width[0] = pps.subpic_height[0] = SIDE;
    for (int i = 0; i < 2; i++) {
        refs[i].sps = &sps; refs[i].pps = &pps; refs[i].frame = &frames[i];
        frames[i].data[0] = samples[i]; frames[i].linesize[0] = SIDE;
    }
    ff_videodsp_init(&fc.vdsp, 8);
    fc.vvcdsp.inter.dmvr[0][0] = sample_0; fc.vvcdsp.inter.dmvr[0][1] = sample_1;
    fc.vvcdsp.inter.dmvr[1][0] = sample_2; fc.vvcdsp.inter.dmvr[1][1] = sample_3;
    fc.vvcdsp.inter.sad = cost;
    unsigned short_search = 0, full_search = 0;
    for (int i = 0; i < 4096; i++) {
        for (int j = 0; j < 25; j++) sad[j] = 513 + (i * 137 + j * 271 + (i ^ j) * 11) % 1237;
        sad[(i / 5) % 25] = (i % 9) * 39;
        if (i % 11 == 0) sad[12] = 7;
        if (i % 13 == 0) sad[16] = sad[17] = sad[18] = 0;
        run(&stock, vdm_stock_refine, vdm_stock_store, i);
        run(&checked, vdm_checked_refine, vdm_checked_store, i);
        if (memcmp(&stock, &checked, sizeof(stock))) {
            fprintf(stderr, "motion case %d differs: %d/%d SAD calls, motion (%d,%d) vs (%d,%d), BDOF %d/%d\n", i,
                    stock.n_sad, checked.n_sad, stock.result.mv[0].x, stock.result.mv[0].y,
                    checked.result.mv[0].x, checked.result.mv[0].y, stock.optical, checked.optical);
            return 1;
        }
        if (stock.n_sad == 1) short_search++;
        if (stock.n_sad == 25) full_search++;
    }
    printf("4096 exact DMVR grid, sample and motion traces; %u centre-only and %u full searches\n",
           short_search, full_search);
    return 0;
}
