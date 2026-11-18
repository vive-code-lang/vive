/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/frame.h"
#include "libavcodec/videodsp.h"
#include "libavcodec/vvc/inter.h"
#include "libavcodec/vvc/intra.h"
#include "libavcodec/vvc/filter.h"
typedef int Refs(const VVCLocalContext *, VVCRefPic *[2], const MvField *);
typedef void Regular(VVCLocalContext *, const MvField *, const MvField *, int, int, int, int, int, int);
Refs stock_refs, checked_refs;
Regular stock_regular, checked_regular;
__typeof__(ff_vvc_predict_inter) stock_inter;
void stock_ciip(VVCLocalContext *lc);

enum { SIDE = 96, STRIDE = SIDE * 2 + 32, SIZE = STRIDE * SIDE, GRID = SIDE / MIN_PU_SIZE };
static VVCFrameContext fc;
static VVCLocalContext lc;
static VVCSPS sps;
static VVCPPS pps;
static H266RawSPS rsps;
static H266RawPPS rpps;
static SliceContext slice;
static H266RawSliceHeader sh;
static VVCFrame refs[2], current;
static AVFrame input[2], target;
static RefPicList list[2];
static CodingUnit cu[2], *head;
static MvField motion[GRID * GRID], refined[GRID * GRID];
static uint8_t reference[2][3][SIZE];

typedef struct State { uint8_t plane[3][SIZE]; MvField grid[GRID*GRID]; int neighbours, status; } State;
static State *result;

static void intra(const VVCLocalContext *ignored, int x, int y, int w, int h, int c)
{
    /* Retain the decoder's actual motion predictors and blend. Give the latter
     * a distinct intra plane so a wrong weight changes the result. */
    int hs = sps.hshift[c], vs = sps.vshift[c], unit = 1 << sps.pixel_shift;
    result->neighbours++;
    for (int dy = 0; dy < (h >> vs); dy++) {
        uint8_t *row = target.data[c] + ((y >> vs) + dy)*target.linesize[c] + (x >> hs)*unit;
        for (int dx = 0; dx < (w >> hs); dx++) {
            uint16_t v = (dx + dy*19 + 7*c) & 255;
            if (unit == 1) row[dx] = v;
            else memcpy(row + 2*dx, &v, 2);
        }
    }
}

static void configure(int depth, int i)
{
    int format = i % 4;
    rsps.sps_chroma_format_idc = format;
    lc.fc = &fc; lc.sc = &slice; slice.sh.r = &sh; slice.rpl = list;
    sps.r = &rsps; pps.r = &rpps; fc.ps.sps = &sps; fc.ps.pps = &pps; fc.frame = &target;
    fc.ref = &current; current.tab_dmvr_mvf = refined; fc.tab.mvf = motion; fc.tab.cus = &head;
    current.pps = &pps; current.sps = &sps;
    sps.bit_depth = depth; sps.pixel_shift = depth > 8;
    sps.min_cb_log2_size_y = 2; sps.ctb_log2_size_y = 5; sps.ctb_size_y = 32;
    pps.width = pps.height = pps.subpic_width[0] = pps.subpic_height[0] = SIDE;
    pps.min_pu_width = GRID;
    sps.hshift[1] = sps.hshift[2] = format == 1 || format == 2;
    sps.vshift[1] = sps.vshift[2] = format == 1;
    for (int l = 0; l < 2; l++) {
        refs[l].sps = &sps; refs[l].pps = &pps; refs[l].frame = &input[l];
        list[l].refs[0].ref = &refs[l]; list[l].refs[0].is_scaled = !!(i & (2 << l)) && i % 7 == 0;
        list[l].refs[0].scale[0] = list[l].refs[0].scale[1] = 1 << 14;
        list[l].nb_refs = 1;
        for (int c = 0; c < 3; c++) {
            input[l].data[c] = reference[l][c]; input[l].linesize[c] = STRIDE;
        }
    }
    memset(cu, 0, sizeof(cu));
    for (int j = 0; j < 2; j++) {
        cu[j].pred_mode = j ? (i % 5 == 0 ? MODE_INTRA : MODE_SKIP) : MODE_INTER;
        cu[j].tree_type = j && i % 3 == 0 ? DUAL_TREE_CHROMA : SINGLE_TREE;
        cu[j].x0 = 32 + 16*j; cu[j].y0 = 24 + 8*(i % 3);
        cu[j].cb_width = cu[j].cb_height = 16;
        cu[j].ciip_flag = !!(i & 1);
        cu[j].pu.mi.num_sb_x = 1 + !!(i & 2); cu[j].pu.mi.num_sb_y = 1 + !!(i & 4);
        cu[j].pu.dmvr_flag = i % 19 == 2; cu[j].pu.bdof_flag = i % 17 == 3;
    }
    head = cu; cu[0].next = cu + 1;
    sh.sh_lmcs_used_flag = !!(i & 8);
    lc.ctb_up_flag = !!(i & 2); lc.ctb_left_flag = !!(i & 4);
    MvField mv = { .pred_flag = 1 + (i / 3) % 3 };
    if (cu[0].pu.dmvr_flag || cu[0].pu.bdof_flag) mv.pred_flag = PF_BI;
    for (int l = 0; l < 2; l++) {
        mv.mv[l].x = (i*5 + l*13) % 57 - 28;
        mv.mv[l].y = (i*11 + l*3) % 59 - 29;
    }
    for (int at = 0; at < GRID*GRID; at++) motion[at] = mv;
    for (int j = 0; j < 2; j++) {
        int x = cu[j].x0, y = cu[j].y0;
        motion[((y-1)>>2)*GRID + ((x+15)>>2)].pred_flag = i & 8 ? PF_INTRA : mv.pred_flag;
        motion[((y+15)>>2)*GRID + ((x-1)>>2)].pred_flag = i & 16 ? PF_INTRA : mv.pred_flag;
    }
}

static void observe(State *state, int i, int checked)
{
    result = state;
    memset(state, 0, sizeof(*state)); memset(refined, 0x32, sizeof(refined));
    for (int c = 0; c < 3; c++) {
        target.linesize[c] = i & 32 ? -STRIDE : STRIDE;
        target.data[c] = state->plane[c] + (i & 32 ? (SIDE - 1)*STRIDE : 0);
    }
    state->status = (checked ? ff_vvc_predict_inter : stock_inter)(&lc, 0);
    lc.cu = &cu[0];
    if (cu[0].ciip_flag) {
        if (checked) ff_vvc_predict_ciip(&lc);
        else stock_ciip(&lc);
    }
    const MvField *mv = &motion[(cu[0].y0 >> 2)*GRID + (cu[0].x0 >> 2)];
    (checked ? checked_regular : stock_regular)(&lc, mv, mv, cu[0].x0, cu[0].y0, 8, 8, 0, 1);
    memcpy(state->grid, refined, sizeof(refined));
}

#ifdef FF_VVC_LMCS_FILTER_STATUS
static int refusals;

static int reject_luma(uint8_t *dst, ptrdiff_t stride, int width, int height, const void *lut)
{
    refusals++;
    return AVERROR_INVALIDDATA;
}

static int check_mapping_status(void)
{
    static State pixels;
    uint16_t boundaries[2] = { 0, 0 };
    result = &pixels;
    configure(10, 8);
    ff_videodsp_init(&fc.vdsp, 10);
    ff_vvc_dsp_init(&fc.vvcdsp, 10);
    fc.vvcdsp.intra.intra_pred = intra;
    fc.vvcdsp.lmcs.filter = reject_luma;
    for (int c = 0; c < 3; ++c) {
        target.linesize[c] = STRIDE;
        target.data[c] = pixels.plane[c];
    }
    if (ff_vvc_predict_inter(&lc, 0) != AVERROR_INVALIDDATA || refusals != 1)
        return 0;
    cu[0].ciip_flag = 1;
    pps.ctb_to_col_bd = pps.ctb_to_row_bd = boundaries;
    if (ff_vvc_reconstruct(&lc, 0, 0, 0) != AVERROR_INVALIDDATA || refusals != 2)
        return 0;
    return ff_vvc_lmcs_filter(&lc, 0, 0) == AVERROR_INVALIDDATA && refusals == 3;
}
#endif

int main(void)
{
    static State stock, checked;
    unsigned pictures = 0, references = 0;
    av_force_cpu_flags(0);
    for (int depth = 8; depth <= 12; depth += 2) {
        ff_videodsp_init(&fc.vdsp, depth);
        ff_vvc_dsp_init(&fc.vvcdsp, depth);
        fc.vvcdsp.intra.intra_pred = intra;
        for (int v = 0; v < 1 << depth; v++) {
            if (depth == 8) fc.ps.lmcs.fwd_lut.u8[v] = 255 - v;
            else fc.ps.lmcs.fwd_lut.u16[v] = (1 << depth) - 1 - v;
        }
        for (int l = 0; l < 2; l++) for (int c = 0; c < 3; c++)
            for (int y = 0; y < SIDE; y++) for (int x = 0; x < SIDE; x++) {
                uint16_t v = (x*257 + y*131 + l*79 + c*19) & ((1 << depth) - 1);
                uint8_t *p = reference[l][c] + y*STRIDE + (x << (depth > 8));
                if (depth == 8) *p = v;
                else memcpy(p,&v,2);
            }
        for (int i = 0; i < 384; i++) {
            configure(depth,i);
            observe(&stock,i,0); observe(&checked,i,1);
            if (memcmp(&stock,&checked,sizeof(stock))) {
                fprintf(stderr,"inter picture differs at depth %d sample %d, intra calls %d/%d\n",
                        depth,i,stock.neighbours,checked.neighbours);
                return 1;
            }
            pictures++;
            for (int mask = 0; mask < 4; mask++) for (int missing = 0; missing < 4; missing++) {
                MvField mv = { .pred_flag = mask };
                VVCRefPic *a[2] = {NULL,NULL}, *b[2] = {NULL,NULL};
                list[0].refs[0].ref = missing & 1 ? NULL : &refs[0];
                list[1].refs[0].ref = missing & 2 ? NULL : &refs[1];
                if (stock_refs(&lc,a,&mv) != checked_refs(&lc,b,&mv) || a[0]!=b[0] || a[1]!=b[1]) return 1;
                references++;
            }
        }
    }
#ifdef FF_VVC_LMCS_FILTER_STATUS
    if (!check_mapping_status()) {
        fprintf(stderr, "VVC reconstruction discarded the LMCS failure\n");
        return 1;
    }
#endif
    printf("%u complete inter CTU/CIIP picture pairs and %u reference binding traces matched\n",pictures,references);
    return 0;
}
