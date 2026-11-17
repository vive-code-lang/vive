/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/hevc/hevcdec.h"

typedef struct { int op, args[18]; } Event;
typedef struct {
    uint32_t rng;
    unsigned count, leaves, stop;
    Event events[2048];
} Trace;
static Trace history[2], *active;
static uint32_t seed = 83233;
static unsigned draw(uint32_t *state) { *state = 1664525u * *state + 1013904223u; return *state >> 12; }
#define RECORD(tag, ...) active->events[active->count++] = (Event){tag,{__VA_ARGS__}}

static int split_bin(HEVCLocalContext *lc, int shift)
{
    int bit = draw(&active->rng) & 1;
    RECORD(1,shift,bit,lc->tu.intra_pred_mode); return bit;
}
static int chroma_bin(HEVCLocalContext *lc, int depth)
{
    int bit = draw(&active->rng) & 1;
    RECORD(2,depth,bit,lc->tu.intra_pred_mode_c); return bit;
}
static int luma_bin(HEVCLocalContext *lc, int depth)
{
    int bit = draw(&active->rng) & 1;
    RECORD(3,depth,bit,lc->tu.intra_pred_mode); return bit;
}
static int hls_transform_unit(HEVCLocalContext *lc, const HEVCLayerContext *layer,
                              const HEVCPPS *pps, const HEVCSPS *sps, int x, int y,
                              int bx, int by, int cx, int cy, int cs, int shift, int q,
                              int luma, int *cb, int *cr)
{
    RECORD(4,x,y,bx,by,cx,cy,cs,shift,q,luma,cb[0],cb[1],cr[0],cr[1],
           lc->tu.intra_pred_mode,lc->tu.intra_pred_mode_c,lc->tu.chroma_mode_c);
    active->leaves++;
    if (active->leaves == active->stop) return AVERROR_INVALIDDATA;
    return 7;
}
static void boundary(HEVCLocalContext *lc, const HEVCLayerContext *l, const HEVCPPS *pps,
                     int x, int y, int shift)
{
    const HEVCSPS *s = pps->sps;
    unsigned cb = (y >> s->log2_min_tb_size) * s->min_tb_width + (x >> s->log2_min_tb_size);
    unsigned pcm = (y >> s->log2_min_pu_size) * s->min_pu_width + (x >> s->log2_min_pu_size);
    RECORD(5,x,y,shift,l->cbf_luma[cb],l->is_pcm[pcm]);
}
#define ff_hevc_split_transform_flag_decode split_bin
#define ff_hevc_cbf_cb_cr_decode chroma_bin
#define ff_hevc_cbf_luma_decode luma_bin
#define ff_hevc_deblocking_boundary_strengths boundary
#define set_deblocking_bypass stock_bypass
#define hls_transform_tree stock_tree
#include "stock_tree.h"
#undef hls_transform_tree
#undef set_deblocking_bypass
#define set_deblocking_bypass stock_bypass
#include "hevc_transform_tree_adapter.h"
#undef set_deblocking_bypass

int main(void)
{
    enum {W=112,H=136,SLOTS=(W/4)*(H/4)};
    static HEVCSPS sps;
    static HEVCPPS pps;
    static HEVCContext dec;
    static HEVCLocalContext loc[2];
    static HEVCLayerContext lay[2];
    static uint8_t cb_grid[2][SLOTS], pcm_grid[2][SLOTS];
    unsigned leaves=0, failures=0, calls=0;
    sps.width=W; sps.height=H; pps.sps=&sps;
    for (unsigned trial=0; trial<4000; trial++) {
        const int root=2+draw(&seed)%5, size=1<<root;
        const int minimum=FFMIN(root,2+(trial&1)), pu=2+((trial>>1)&1);
        const int max=minimum+draw(&seed)%(6-minimum);
        const int depth=trial%4 ? 0 : 1+draw(&seed)%3;
        const int max_depth=draw(&seed)%5;
        const int x=4*(draw(&seed)%((W-size)/4+1)), y=4*(draw(&seed)%((H-size)/4+1));
        const int bx=depth ? x+2 : x, by=depth ? y+3 : y, quadrant=depth ? draw(&seed)%4 : 0;
        const int cx=x/2, cy=y/2, cbshift=FFMIN(6,root+depth);
        const int pred=draw(&seed)%2, part=root>minimum ? draw(&seed)%8 : 0;
        const int intra_split=pred==MODE_INTRA && root>minimum && (draw(&seed)&1);
        const int bypass=draw(&seed)&1;
        const unsigned flags = draw(&seed)&15;
        const int cb[2]={flags&1, (flags>>1)&1}, cr[2]={(flags>>2)&1,(flags>>3)&1};
        const uint32_t stream=draw(&seed);
        const unsigned stop=trial%5 ? 0 : 1+(trial%9);
        int status[2];
        sps.chroma_format_idc=trial%4; sps.log2_min_tb_size=minimum; sps.log2_max_trafo_size=max;
        sps.log2_min_pu_size=pu; sps.max_transform_hierarchy_depth_inter=draw(&seed)%4;
        sps.min_tb_width=W>>minimum; sps.min_tb_height=H>>minimum;
        sps.min_pu_width=W>>pu; sps.min_pu_height=H>>pu;
        dec.sh.disable_deblocking_filter_flag=draw(&seed)%3==0;
        pps.transquant_bypass_enable_flag=draw(&seed)&1;
        for (int a=0;a<2;a++) {
            active=&history[a]; active->rng=stream; active->count=active->leaves=0; active->stop=stop;
            memset(cb_grid[a],0x50,sizeof(cb_grid[a])); memset(pcm_grid[a],0x90,sizeof(pcm_grid[a]));
            lay[a].cbf_luma=cb_grid[a]; lay[a].is_pcm=pcm_grid[a];
            HEVCLocalContext *lc=&loc[a]; lc->parent=&dec;
            lc->cu.pred_mode=pred;lc->cu.part_mode=part;lc->cu.intra_split_flag=intra_split;
            lc->cu.cu_transquant_bypass_flag=bypass; lc->cu.max_trafo_depth=max_depth;
            lc->tu.intra_pred_mode=33;lc->tu.intra_pred_mode_c=12;lc->tu.chroma_mode_c=0;
            for (int k=0;k<4;k++) {
                lc->pu.intra_pred_mode[k]=10+k;lc->pu.intra_pred_mode_c[k]=21+k;
                lc->pu.chroma_mode_c[k]=4-k;
            }
            if (a==0)
                status[a]=stock_tree(lc,&lay[a],&pps,&sps,x,y,bx,by,cx,cy,cbshift,root,depth,quadrant,cb,cr);
            else
                status[a]=hls_transform_tree(lc,&lay[a],&pps,&sps,x,y,bx,by,cx,cy,cbshift,root,depth,quadrant,cb,cr);
        }
        if (status[0]!=status[1] || history[0].count!=history[1].count ||
            memcmp(history[0].events,history[1].events,history[0].count*sizeof(Event)) ||
            memcmp(cb_grid[0],cb_grid[1],SLOTS) || memcmp(pcm_grid[0],pcm_grid[1],SLOTS) ||
            loc[0].tu.intra_pred_mode!=loc[1].tu.intra_pred_mode ||
            loc[0].tu.intra_pred_mode_c!=loc[1].tu.intra_pred_mode_c ||
            loc[0].tu.chroma_mode_c!=loc[1].tu.chroma_mode_c) {
            fprintf(stderr,"trial %u root %d minimum %d depth %d flags %u events %u/%u\n",
                    trial,root,minimum,depth,flags,history[0].count,history[1].count);
            return 1;
        }
        leaves+=history[0].leaves; calls+=history[0].count; failures+=status[0]<0;
        stock_bypass(pcm_grid[0],&sps,W-5,H-11,root);
        if (!vive_hevc_transform_mark(pcm_grid[1],SLOTS,sps.min_pu_width,W,H,
                                      W-5,H-11,root,pu,2)) return 2;
        if (memcmp(pcm_grid[0],pcm_grid[1],SLOTS)) return 2;
    }
    printf("4000 stock/Surface trees, %u leaves, %u callback events and %u rejected leaves matched\n",
           leaves,calls,failures);
    return 0;
}
