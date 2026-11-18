/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/frame.h"
#include "libavutil/intreadwrite.h"
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/filter.h"

__typeof__(ff_vvc_deblock_vertical) stock_ff_vvc_deblock_vertical;
__typeof__(ff_vvc_deblock_horizontal) stock_ff_vvc_deblock_horizontal;

enum { SIDE = 128, GRID = SIDE/4, CELLS = GRID*GRID, PAD = 16, ROW = (SIDE+2*PAD)*2, SIZE = ROW*(SIDE+2*PAD) };
typedef struct Lane { int active, beta, tc, no_p, no_q, left, right; } Lane;
typedef struct Event {
    int read_level, axis, channel, x, y, stride, extra, level;
    Lane lane[4];
} Event;
typedef struct Trace { Event *events; int count; } Trace;

static VVCLocalContext lc;
static VVCFrameContext fc;
static VVCPPS pps;
static VVCSPS sps;
static H266RawSPS raw;
static AVFrame image;
static uint8_t pixels[3][SIZE], strengths[2][3][CELLS], max_p[2][CELLS], max_q[2][CELLS];
static uint8_t modes[2][CELLS], sizes[2][CELLS];
static int8_t qp[3][CELLS];
static DBParams params[16];
static Trace *log_events;
static int start_x, start_y, end_x, end_y;

static Event *append(const uint8_t *ptr, ptrdiff_t stride, int axis)
{
    uintptr_t location = (uintptr_t)ptr - (uintptr_t)pixels;
    int c = location / SIZE;
    av_assert0(c >= 0 && c < 3);
    int unit = 1 << sps.pixel_shift;
    int storage = location % SIZE;
    int row = storage / ROW;
    int row_zero = stride > 0 ? PAD : SIDE + PAD - 1;
    Event *e = av_dynarray2_add((void **)&log_events->events, &log_events->count, sizeof(*e), NULL);
    av_assert0(e);
    memset(e, 0, sizeof(*e));
    e->axis = axis; e->channel = c; e->stride = stride;
    e->x = (storage % ROW / unit - PAD) << sps.hshift[c];
    e->y = ((stride > 0 ? row - row_zero : row_zero - row)) << sps.vshift[c];
    return e;
}

static int ladf(const uint8_t *p, ptrdiff_t pitch, int axis)
{
    Event *e = append(p, pitch, axis);
    const uint8_t *left = p - (axis ? (1 << sps.pixel_shift) : pitch);
    int a = sps.pixel_shift ? AV_RN16(p) : *p, b = sps.pixel_shift ? AV_RN16(left) : *left;
    e->read_level = 1;
    return e->level = (a + b + 1) >> 1;
}

static int level_h(const uint8_t *p, ptrdiff_t s) { return ladf(p, s, 0); }
static int level_v(const uint8_t *p, ptrdiff_t s) { return ladf(p, s, 1); }

static void filter(uint8_t *ptr, ptrdiff_t stride, const int32_t *beta, const int32_t *tc,
                   const uint8_t *no_p, const uint8_t *no_q, const uint8_t *left, const uint8_t *right,
                   int extra, int axis, int chroma)
{
    Event *e = append(ptr, stride, axis);
    int c = e->channel;
    av_assert0(chroma == !!c);
    const int count = 2 << (axis ? sps.vshift[c] : sps.hshift[c]);
    e->extra = extra;
    for (int i = 0; i < count; i++) {
        const int x = e->x + (axis ? 0 : 4*i), y = e->y + (axis ? 4*i : 0);
        Lane *l = &e->lane[i];
        l->active = x < end_x && y < end_y && strengths[axis][c][(y/4)*pps.min_tu_width + x/4] != 0;
        l->tc = tc[i]; l->no_p = no_p[i]; l->no_q = no_q[i];
        /* FFmpeg leaves beta and extents unspecified for inactive lanes, even
         * when a different lane in the group selects the DSP callback. */
        if (l->active) { l->beta = beta[i]; l->left = left[i]; l->right = right[i]; }
    }
}

#define EDGE_CALLBACK(name, axis, chroma) \
    static void name(uint8_t *p, ptrdiff_t stride, const int32_t *beta, const int32_t *tc, \
                     const uint8_t *no_p, const uint8_t *no_q, const uint8_t *lp, const uint8_t *lq, int extra) \
    { filter(p, stride, beta, tc, no_p, no_q, lp, lq, extra, axis, chroma); }
EDGE_CALLBACK(luma_h, 0, 0)
EDGE_CALLBACK(luma_v, 1, 0)
EDGE_CALLBACK(chroma_h, 0, 1)
EDGE_CALLBACK(chroma_v, 1, 1)
#undef EDGE_CALLBACK

static void init(void)
{
    lc.fc = &fc; fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw;
    fc.frame = &image; fc.tab.deblock = params;
    for (int axis = 0; axis < 2; axis++) {
        fc.tab.max_len_p[axis] = max_p[axis]; fc.tab.max_len_q[axis] = max_q[axis];
        fc.tab.cpm[axis] = modes[axis];
        for (int c = 0; c < 3; c++) fc.tab.bs[axis][c] = strengths[axis][c];
    }
    fc.tab.tb_height[CHROMA] = sizes[0]; fc.tab.tb_width[CHROMA] = sizes[1];
    for (int c = 0; c < 3; c++) fc.tab.qp[c] = qp[c];
    fc.vvcdsp.lf.ladf_level[0] = level_h; fc.vvcdsp.lf.ladf_level[1] = level_v;
    fc.vvcdsp.lf.filter_luma[0] = luma_h; fc.vvcdsp.lf.filter_luma[1] = luma_v;
    fc.vvcdsp.lf.filter_chroma[0] = chroma_h; fc.vvcdsp.lf.filter_chroma[1] = chroma_v;
}

static int setup(int seed)
{
    sps.bit_depth = 8 + 2 * (seed % 3); sps.pixel_shift = sps.bit_depth > 8;
    const int unit = 1 << sps.pixel_shift;
    sps.qp_bd_offset = 6 * (sps.bit_depth - 8);
    sps.ctb_log2_size_y = 5 + seed % 2; sps.ctb_size_y = 1 << sps.ctb_log2_size_y;
    sps.min_cb_log2_size_y = 2 + (seed/4) % 2;
    int cb = 1 << sps.min_cb_log2_size_y;
    pps.width = 64 + 4 * (seed % 15); pps.height = 64 + 4 * ((seed / 3) % 15);
    pps.min_tu_width = pps.width/4; pps.min_tu_height = pps.height/4;
    pps.min_cb_width = (pps.width+cb-1)/cb; pps.min_cb_height = (pps.height+cb-1)/cb;
    int nx = (pps.width+sps.ctb_size_y-1)/sps.ctb_size_y, ny = (pps.height+sps.ctb_size_y-1)/sps.ctb_size_y;
    int rx = (seed/7) % nx, ry = (seed/13) % ny, rs = ry*nx+rx;
    start_x = rx*sps.ctb_size_y; start_y = ry*sps.ctb_size_y;
    end_x = FFMIN(start_x+sps.ctb_size_y,pps.width); end_y = FFMIN(start_y+sps.ctb_size_y,pps.height);
    int chroma = raw.sps_chroma_format_idc = seed % 4;
    sps.hshift[1] = sps.hshift[2] = chroma == 1 || chroma == 2;
    sps.vshift[1] = sps.vshift[2] = chroma == 1;
    raw.sps_palette_enabled_flag = !!(seed & 4); raw.sps_ladf_enabled_flag = !!(seed & 8);
    raw.sps_ladf_lowest_interval_qp_offset = (seed%15)-7;
    sps.num_ladf_intervals = 2 + seed%4;
    for (int i = 0; i < sps.num_ladf_intervals-1; i++) {
        raw.sps_ladf_qp_offset[i] = ((seed+i)%21)-10;
        sps.ladf_interval_lower_bound[i+1] = ((i+1)*37) << (sps.bit_depth-8);
    }
    static const int lengths[] = { 1, 2, 3, 5, 7 };
    for (int axis = 0; axis < 2; axis++) for (int i = 0; i < CELLS; i++) {
        max_p[axis][i] = lengths[(seed+i+axis)%5]; max_q[axis][i] = lengths[(seed+2*i+3*axis)%5];
        modes[axis][i] = (i+seed+axis)%7 == 0 ? MODE_PLT : MODE_INTER;
        sizes[axis][i] = 4 << ((i+axis*seed)%4);
        for (int c = 0; c < 3; c++) strengths[axis][c][i] = ((i+seed*11+c+axis)%5)%3;
    }
    for (int c = 0; c < 3; c++) {
        params[rs].tc_offset[c] = (seed + 9*c)%25-12; params[rs].beta_offset[c] = (seed*3+7*c)%25-12;
        for (int i = 0; i < CELLS; i++) {
            int value = (i*7+seed*3+c) % (64+sps.qp_bd_offset) - sps.qp_bd_offset;
            qp[c][i] = value + (c ? sps.qp_bd_offset : 0);
        }
        image.linesize[c] = (seed & 16) ? -ROW : ROW;
        int head = (seed & 16) ? SIDE+PAD-1 : PAD;
        image.data[c] = pixels[c] + head*ROW + PAD*unit;
        for (int y = 0; y < SIDE; y++) for (int x = 0; x < SIDE; x++) {
            uint8_t *p = image.data[c]+(ptrdiff_t)y*image.linesize[c]+x*unit;
            int value = ((x*3+y*7+seed) & 255) << (sps.bit_depth-8);
            if (unit==1) *p = value; else AV_WN16(p,value);
        }
    }
    return rs;
}

int main(void)
{
    unsigned filters = 0, levels = 0, masked = 0, partials = 0, negative = 0, active_zero_tc = 0;
    init();
    for (int n = 0; n < 384; n++) {
        int rs = setup(n);
        Trace observed[2] = {{0}};
        for (int v = 0; v < 2; v++) {
            log_events = observed+v;
            (v ? ff_vvc_deblock_vertical : stock_ff_vvc_deblock_vertical)(&lc, start_x, start_y, rs);
            (v ? ff_vvc_deblock_horizontal : stock_ff_vvc_deblock_horizontal)(&lc, start_x, start_y, rs);
        }
        if (observed[0].count != observed[1].count) {
            fprintf(stderr,"case %d: %d vs %d callbacks\n",n,observed[0].count,observed[1].count);
            return 1;
        }
        for (int i = 0; i < observed[0].count; i++) {
            const Event *a = observed[0].events+i, *b = observed[1].events+i;
            if (memcmp(a,b,sizeof(*a))) {
                fprintf(stderr,"case %d callback %d axis %d c%d at %d,%d. Stock/checked extra %d/%d level %d/%d\n",
                        n,i,a->axis,a->channel,a->x,a->y,a->extra,b->extra,a->level,b->level);
                for (int k=0;k<4;k++)
                    fprintf(stderr,"lane %d active %d/%d beta %d/%d tc %d/%d masks %d,%d/%d,%d lengths %d,%d/%d,%d\n",
                            k,a->lane[k].active,b->lane[k].active,a->lane[k].beta,b->lane[k].beta,a->lane[k].tc,b->lane[k].tc,
                            a->lane[k].no_p,a->lane[k].no_q,b->lane[k].no_p,b->lane[k].no_q,a->lane[k].left,a->lane[k].right,b->lane[k].left,b->lane[k].right);
                return 1;
            }
            levels += a->read_level;
            filters += !a->read_level;
            negative += a->stride < 0;
            for (int k=0; k<4; k++) {
                masked += a->lane[k].no_p || a->lane[k].no_q;
                active_zero_tc += a->lane[k].active && !a->lane[k].tc;
            }
        }
        partials += end_x-start_x < sps.ctb_size_y || end_y-start_y < sps.ctb_size_y;
        av_free(observed[0].events); av_free(observed[1].events);
    }
    printf("384 CTUs (%u partial), %u filter callbacks, %u LADF reads, %u negative-stride events, "
           "%u protected palette lanes, %u active zero-TC lanes matched\n",
           partials, filters, levels, negative, masked, active_zero_tc);
    return 0;
}
