/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/ctu.h"
#include "libavcodec/vvc/ps.h"

__typeof__(ff_vvc_decode_neighbour) ref_ff_vvc_decode_neighbour;
__typeof__(ff_vvc_set_neighbour_available) ref_ff_vvc_set_neighbour_available;
__typeof__(ff_vvc_ep_init_stat_coeff) ref_ff_vvc_ep_init_stat_coeff;
__typeof__(ff_vvc_get_qPy) ref_ff_vvc_get_qPy;

int main(void)
{
    enum { COLS = 5, ROWS = 4 };
    static VVCLocalContext stock, vive;
    static VVCFrameContext fc;
    static SliceContext sc;
    static VVCSPS sps;
    static VVCPPS pps;
    static H266RawSPS raw;
    static H266RawSliceHeader slice;
    static uint16_t columns[COLS + 1], rows[ROWS + 1];
    static int16_t slices[COLS * ROWS];
    static int8_t qps[COLS * ROWS];
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw;
    stock.fc = vive.fc = &fc; stock.sc = vive.sc = &sc; sc.sh.r = &slice;
    fc.tab.slice_idx = slices; fc.tab.qp[LUMA] = qps;
    pps.ctb_to_col_bd = columns; pps.ctb_to_row_bd = rows;
    pps.ctb_width = COLS; pps.ctb_height = ROWS; pps.ctb_count = COLS * ROWS;
    pps.min_cb_width = COLS; pps.min_cb_height = ROWS;
    int boundaries = 0, neighbours = 0, queries = 0;
    for (unsigned p = 0; p < 256; p++) {
        sps.ctb_log2_size_y = 5 + p % 3;
        sps.ctb_size_y = 1 << sps.ctb_log2_size_y;
        sps.min_cb_log2_size_y = 2;
        pps.width  = COLS * sps.ctb_size_y - (p & 7);
        pps.height = ROWS * sps.ctb_size_y - ((p >> 1) & 7);
        raw.sps_subpic_ctu_top_left_x[0] = p % COLS;
        raw.sps_subpic_ctu_top_left_y[0] = p % ROWS;
        for (int i = 1; i < COLS; i++) columns[i] = (p >> (i-1)) & 1 ? i : columns[i-1];
        for (int i = 1; i < ROWS; i++) rows[i] = (p >> (i+3)) & 1 ? i : rows[i-1];
        columns[COLS] = COLS; rows[ROWS] = ROWS;
        for (int i = 0; i < COLS * ROWS; i++) {
            slices[i] = (p + i) / (1 + p % 8) - 12;
            qps[i] = (int8_t)(p + 13 * i);
        }
        for (int ry = 0; ry < ROWS; ry++) for (int rx = 0; rx < COLS; rx++) {
            int rs = ry * COLS + rx, x = rx * sps.ctb_size_y, y = ry * sps.ctb_size_y;
            ref_ff_vvc_decode_neighbour(&stock,x,y,rx,ry,rs);
            ff_vvc_decode_neighbour(&vive,x,y,rx,ry,rs);
            if (stock.end_of_tiles_x != vive.end_of_tiles_x || stock.end_of_tiles_y != vive.end_of_tiles_y ||
                stock.boundary_flags != vive.boundary_flags || stock.ctb_left_flag != vive.ctb_left_flag ||
                stock.ctb_up_flag != vive.ctb_up_flag || stock.ctb_up_left_flag != vive.ctb_up_left_flag ||
                stock.ctb_up_right_flag != vive.ctb_up_right_flag) return 1;
            boundaries++;
            for (int oy = 0; oy < sps.ctb_size_y; oy += 8) for (int ox = 0; ox < sps.ctb_size_y; ox += 8)
                for (int step = 0; step < 2; step++) {
                    int w = step ? 4 : sps.ctb_size_y - ox;
                    ref_ff_vvc_set_neighbour_available(&stock,x+ox,y+oy,w,8);
                    ff_vvc_set_neighbour_available(&vive,x+ox,y+oy,w,8);
                    if (memcmp(&stock.na,&vive.na,sizeof(stock.na))) return 1;
                    neighbours++;
                }
            if (ref_ff_vvc_get_qPy(&fc,rx*4+1,ry*4+2) != ff_vvc_get_qPy(&fc,rx*4+1,ry*4+2)) return 1;
            queries++;
        }
    }
    EntryPoint a = {0}, b = {0};
    for (int depth = 8; depth <= 16; depth++) for (int adapt = 0; adapt <= 1; adapt++) {
        ref_ff_vvc_ep_init_stat_coeff(&a,depth,adapt);
        ff_vvc_ep_init_stat_coeff(&b,depth,adapt);
        if (memcmp(a.stat_coeff,b.stat_coeff,sizeof(a.stat_coeff))) return 1;
    }
    printf("%d CTU boundaries, %d CU neighbourhoods, %d signed QP lookups and 18 Rice initializations matched\n",
           boundaries,neighbours,queries);
    return 0;
}
