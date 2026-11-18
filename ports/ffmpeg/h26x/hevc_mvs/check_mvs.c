/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/progressframe.h"

extern __typeof__(ff_hevc_set_neighbour_available) stock_neighbours;
extern __typeof__(ff_hevc_luma_mv_merge_mode) stock_merge;
extern __typeof__(ff_hevc_luma_mv_mvp_mode) stock_predict;

/* Each reference list can await a bottom-right row and a centre row. */
static struct {
    int count, row[4];
} trace[2];
static int active;
static unsigned progress_waits;

void observe_progress(const ProgressFrame *frame, int row)
{
    if (trace[active].count == 4) abort();
    trace[active].row[trace[active].count++] = row;
}

static void start_call(int side)
{
    active = side;
    trace[side].count = 0;
}

static int same_progress(void)
{
    progress_waits += trace[0].count;
    return trace[0].count == trace[1].count &&
           !memcmp(trace[0].row, trace[1].row, trace[0].count * sizeof(int));
}

static uint32_t state = 0xe8c5630d;
static uint32_t next(void)
{
    state = state * 1664525 + 1013904223;
    return state >> 8;
}

static unsigned z_order(unsigned x, unsigned y)
{
    unsigned z = 0;
    for (unsigned step = 1; step < 16; step <<= 1)
        z += !!(x & step) * step * step + !!(y & step) * 2 * step * step;
    return z;
}

static int same_field(const MvField *a, const MvField *b)
{
    return a->pred_flag == b->pred_flag && !memcmp(a->mv, b->mv, sizeof(a->mv)) &&
           !memcmp(a->ref_idx, b->ref_idx, sizeof(a->ref_idx));
}

int main(void)
{
    static AVCodecContext codec;
    static HEVCContext s;
    static HEVCLocalContext stock, checked;
    static HEVCSPS sps;
    static HEVCPPS pps;
    static HEVCFrame frame, col;
    static MvField current[32*32 + 1], history[32*32 + 1], pattern[8];
    static RefPicListTab references, colrefs, *tables[16];
    static int map[16], order[17*17];
    static const int widths[]  = {4,8,8,16,8,16,32,16};
    static const int heights[] = {8,4,8,8,16,16,16,32};
    unsigned neighbours = 0, merges = 0, predictions = 0;

    s.avctx = &codec;
    s.cur_frame = &frame;
    frame.refPicList = references.refPicList;
    frame.tab_mvf = current;
    stock.parent = checked.parent = &s;
    pps.sps = &sps;
    pps.ctb_addr_rs_to_ts = map;
    pps.min_tb_addr_zs = order;
    col.pps = &pps;
    col.rpl_tab = tables;
    for (int i = 0; i < 16; i++) {
        map[i] = i;
        tables[i] = &colrefs;
    }
    sps.width = sps.height = 128;
    sps.log2_min_pu_size = sps.log2_min_tb_size = 2;
    sps.min_pu_width = 32;

    for (int scene = 0; scene < 160; scene++) {
        int shift = sps.log2_ctb_size = 5 + (scene & 1);
        int mask = sps.tb_mask = (1 << (shift - 2)) - 1;
        sps.ctb_width = sps.ctb_height = 128 >> shift;
        for (int y = 0; y <= mask; y++)
            for (int x = 0; x <= mask; x++)
                order[y * (mask + 2) + x] = z_order(x, y);
        s.poc = (int)(next() % 257) - 128;
        col.poc = s.poc + (int)(next() % 75) - 37;
        s.collocated_ref = scene % 7 == 0 ? NULL : &col;
        col.tab_mvf = scene % 9 == 0 ? NULL : history;
        s.sh.slice_type = scene % 3 ? HEVC_SLICE_B : HEVC_SLICE_P;
        s.sh.slice_temporal_mvp_enabled_flag = scene % 4 != 0;
        s.sh.collocated_list = scene & 1;
        codec.active_thread_type = scene & 1 ? FF_THREAD_FRAME : 0;
        s.sh.max_num_merge_cand = 1 + scene % 5;
        pps.log2_parallel_merge_level = 2 + scene % 3;
        for (int l = 0; l < 2; l++) {
            int n = 1 + next() % 5;
            s.sh.nb_refs[l] = references.refPicList[l].nb_refs = colrefs.refPicList[l].nb_refs = n;
            for (int i = 0; i < n; i++) {
                RefPicList *a = &references.refPicList[l], *b = &colrefs.refPicList[l];
                a->list[i] = s.poc + (scene % 5 ? (int)(next() % 1025) - 512 : 0);
                b->list[i] = col.poc + (scene % 6 ? (int)(next() % 1025) - 512 : 0);
                a->isLongTerm[i] = next() % 4 == 0;
                b->isLongTerm[i] = next() % 4 == 0;
            }
        }
        for (int i = 0; i < 8; i++) {
            MvField *f = &pattern[i];
            f->pred_flag = (i + scene) % 4;
            for (int l = 0; l < 2; l++) {
                f->ref_idx[l] = next() % (unsigned)s.sh.nb_refs[l];
                f->mv[l] = (Mv){(int16_t)next(), (int16_t)next()};
            }
        }
        for (int i = 0; i < 32*32 + 1; i++) {
            current[i] = pattern[next() % (scene % 5 + 1)];
            history[i] = pattern[next() % 8];
        }
        for (int k = 0; k < 95; k++) {
            unsigned shape = next() % 8;
            int w = widths[shape], h = heights[shape];
            int x = 4 * (next() % ((128 - w)/4 + 1));
            int y = 4 * (next() % ((128 - h)/4 + 1));
            int log_cb = 3 + (shape > 2) + (shape > 5);
            int part = k % 2;
            stock.cu.part_mode = checked.cu.part_mode = next() % 8;
            stock.cu.x = checked.cu.x = x & ~7;
            stock.cu.y = checked.cu.y = y & ~7;
            stock.end_of_tiles_x = checked.end_of_tiles_x = k%6 ? 128 : x + w;
            stock.end_of_tiles_y = checked.end_of_tiles_y = k%7 ? 128 : y + h;
            unsigned flags = next();
            stock.ctb_left_flag = checked.ctb_left_flag = x >= (1 << shift) && (flags & 1);
            stock.ctb_up_flag = checked.ctb_up_flag = y >= (1 << shift) && (flags & 2);
            stock.ctb_up_left_flag = checked.ctb_up_left_flag = x >= (1 << shift) && y >= (1 << shift) && (flags & 4);
            stock.ctb_up_right_flag = checked.ctb_up_right_flag = x+w<128 && y >= (1 << shift) && (flags & 8);
            stock_neighbours(&stock, x,y,w,h,shift);
            ff_hevc_set_neighbour_available(&checked, x,y,w,h,shift);
            if (memcmp(&stock.na,&checked.na,sizeof(stock.na))) {
                fprintf(stderr,"neighbours scene %d block %d\n",scene,k); return 1;
            }
            neighbours++;
            for (int list = 0; list < 2; list++) {
                for (int target = 0; target < 2; target++) {
                    MvField a = pattern[next()%8], b = a;
                    start_call(0);
                    stock_predict(&stock,&pps,x,y,w,h,log_cb,part,0,&a,target,list);
                    start_call(1);
                    ff_hevc_luma_mv_mvp_mode(&checked,&pps,x,y,w,h,log_cb,part,0,&b,target,list);
                    if (!same_field(&a,&b) || !same_progress()) {
                        fprintf(stderr,"MVP scene %d block %d list %d target %d: %d,%d vs %d,%d\n",
                                scene,k,list,target,a.mv[list].x,a.mv[list].y,b.mv[list].x,b.mv[list].y);
                        return 1;
                    }
                    predictions++;
                }
            }
            for (int target = 0; target < s.sh.max_num_merge_cand; target++) {
                MvField a = {0}, b = {0};
                start_call(0);
                stock_merge(&stock,&pps,x,y,w,h,log_cb,part,target,&a);
                start_call(1);
                ff_hevc_luma_mv_merge_mode(&checked,&pps,x,y,w,h,log_cb,part,target,&b);
                if (!same_field(&a,&b) || !same_progress() || memcmp(&stock.na,&checked.na,sizeof(stock.na))) {
                    fprintf(stderr,"merge scene %d block %d target %d: flags %d/%d; refs %d,%d/%d,%d; vector %d,%d/%d,%d\n",
                            scene,k,target,a.pred_flag,b.pred_flag,a.ref_idx[0],a.ref_idx[1],b.ref_idx[0],b.ref_idx[1],
                            a.mv[0].x,a.mv[0].y,b.mv[0].x,b.mv[0].y);
                    return 1;
                }
                merges++;
            }
        }
    }
    printf("Matched %u neighbour masks, %u merge fields and %u MVP fields and %u reference-row waits against FFmpeg.\n",
           neighbours,merges,predictions,progress_waits);
    return 0;
}
