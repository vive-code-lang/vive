/* SPDX-License-Identifier: LGPL-2.1-or-later
 * Test-only observation after the native partition workers have returned. */
#include <stdio.h>
#include <stdlib.h>
static void me_write_partition(const int32_t row[24])
{
    static FILE *file;
    if (!file) file = fopen(getenv("VIVE_ME_TRACE"),"wb");
    if (!file || fwrite(row,24*sizeof(*row),1,file) != 1) abort();
}
static int me_trace_four(MPVEncContext *s,int mx,int my,int shift)
{
    int cost = h263_mv4_search(s,mx,my,shift);
    int32_t row[24] = {4,s->c.mb_x,s->c.mb_y,mx,my,cost,s->me.xmax,s->me.ymax,s->me.pred_x,s->me.pred_y};
    for (int i = 0; i < 4; i++) {
        row[10+2*i] = s->c.cur_pic.motion_val[0][s->c.block_index[i]][0];
        row[11+2*i] = s->c.cur_pic.motion_val[0][s->c.block_index[i]][1];
    }
    me_write_partition(row);
    return cost;
}
static int me_trace_fields(MPVEncContext *s,int ref,int16_t (*tables[2][2])[2],
                           uint8_t *select[2],int mx,int my,int user)
{
    int cost = interlaced_search(s,ref,tables,select,mx,my,user);
    int i = s->c.mb_x+s->c.mb_y*s->c.mb_stride;
    int32_t row[24] = {2,s->c.mb_x,s->c.mb_y,mx,my,cost,s->me.xmax,s->me.ymax,s->me.pred_x,s->me.pred_y,
                       ref,select[0][i],select[1][i],user};
    for (int b = 0; b < 2; b++)
        for (int f = 0; f < 2; f++) {
            row[14+4*b+2*f] = tables[b][f][i][0];
            row[15+4*b+2*f] = tables[b][f][i][1];
        }
    me_write_partition(row);
    return cost;
}
#define h263_mv4_search me_trace_four
#define interlaced_search me_trace_fields
