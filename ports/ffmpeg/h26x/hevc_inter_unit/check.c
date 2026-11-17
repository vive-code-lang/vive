/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/hevc/hevcdec.h"

static struct { int merge, index, dir, ref, mvp; MvField merged; Mv delta[2],base[2]; } f;
static int64_t events[2][512];
static unsigned used[2], phase;
static void record(const int64_t *v, size_t n)
{
    events[phase][used[phase]++]=n;
    memcpy(events[phase]+used[phase],v,n*sizeof(*v)); used[phase]+=n;
}
#define EV(...) record((int64_t[]){__VA_ARGS__},sizeof((int64_t[]){__VA_ARGS__})/sizeof(int64_t))
#define PTR(x) ((intptr_t)(x))
#define ff_hevc_merge_flag_decode(lc) (EV(1),f.merge)
#define ff_hevc_merge_idx_decode(lc) (EV(2),f.index)
#define ff_hevc_luma_mv_merge_mode(l,p,x,y,w,h,cb,part,idx,m) \
    do { EV(3,x,y,w,h,cb,part,idx); *(m)=f.merged; } while(0)
#define ff_hevc_set_neighbour_available(lc,x,y,w,h,n) EV(4,x,y,w,h,n)
#define ff_hevc_inter_pred_idc_decode(lc,w,h) (EV(5,w,h),f.dir)
#define ff_hevc_ref_idx_lx_decode(lc,n) (EV(6,n),f.ref%(n))
#define ff_hevc_hls_mvd_coding(lc,x,y,i) do {EV(7,x,y,i);(lc)->pu.mvd=f.delta[i];} while(0)
#define ff_hevc_mvp_lx_flag_decode(lc) (EV(8),f.mvp)
#define ff_hevc_luma_mv_mvp_mode(l,p,x,y,w,h,cb,part,idx,m,fl,i) \
    do { EV(9,x,y,w,h,cb,part,idx,(m)->pred_flag,(m)->ref_idx[i],fl,i);(m)->mv[i]=f.base[i];} while(0)
#define ff_progress_frame_await(r,y) EV(10,PTR(r),y)
#define luma_mc_uni(l,p,s,d,ds,r,m,X,Y,w,h,a,b) EV(11,PTR(d),ds,PTR(r),(m)->x,(m)->y,X,Y,w,h,a,b)
#define chroma_mc_uni(l,p,s,d,ds,r,rs,i,X,Y,w,h,m,a,b) \
    EV(12,PTR(d),ds,PTR(r),rs,i,X,Y,w,h,(m)->mv[i].x,(m)->mv[i].y,a,b)
#define luma_mc_bi(l,p,s,d,ds,r,m0,X,Y,w,h,r1,m1,m) \
    EV(13,PTR(d),ds,PTR(r),(m0)->x,(m0)->y,X,Y,w,h,PTR(r1),(m1)->x,(m1)->y,(m)->pred_flag)
#define chroma_mc_bi(l,p,s,d,ds,r,r1,X,Y,w,h,m,c) \
    EV(14,PTR(d),ds,PTR(r),PTR(r1),X,Y,w,h,(m)->mv[0].x,(m)->mv[1].x,c)

#include "stock_inter.h"
#include "hevc_inter_unit_adapter.h"

static uint32_t seed=111561;
static unsigned rnd(void) { seed=1664525u*seed+1013904223;return seed>>8; }

int main(void)
{
    enum { W=128,N=32*32 };
    static HEVCContext s;
    static AVCodecContext av;
    static HEVCLocalContext lc;
    static HEVCLayerContext layer;
    static HEVCSPS sp;
    static HEVCPPS pp;
    static HEVCFrame pic,refs[2][3];
    static RefPicList lists[2];
    static AVFrame frame[7];
    static MvField grid[2][N];
    static uint8_t pix[7][3][W*(W+4)*2],skip[16*16];
    s.avctx=&av;s.cur_frame=&pic;lc.parent=&s;pic.f=frame;pic.refPicList=lists;layer.skip_flag=skip;
    for(int i=0;i<7;i++) for(int c=0;c<3;c++) frame[i].data[c]=pix[i][c];
    for(int trial=0;trial<6500;trial++) {
        int log=3+rnd()%4,n=1<<log,x=(rnd()%(W/n))*n,y=(rnd()%(W/n))*n;
        int w=(rnd()&1)?n:n/2,h=(rnd()&1)?n:n/2,part=rnd()%4;
        sp.log2_min_pu_size=2+rnd()%2;sp.min_pu_width=sp.min_pu_height=W>>sp.log2_min_pu_size;
        sp.log2_ctb_size=6;sp.log2_min_cb_size=3;sp.min_cb_width=sp.min_cb_height=W/8;
        sp.chroma_format_idc=trial%4;sp.hshift[1]=sp.hshift[2]=sp.chroma_format_idc==1||sp.chroma_format_idc==2;
        sp.vshift[1]=sp.vshift[2]=sp.chroma_format_idc==1;sp.pixel_shift=rnd()&1;
        for(int i=0;i<7;i++) for(int c=0;c<3;c++) frame[i].linesize[c]=(W+c*2)<<sp.pixel_shift;
        av.active_thread_type=(trial&1)?FF_THREAD_FRAME:0;
        s.sh.slice_type=(rnd()&1)?HEVC_SLICE_B:HEVC_SLICE_P;s.sh.mvd_l1_zero_flag=rnd()&1;
        s.sh.max_num_merge_cand=1+rnd()%5;f.index=rnd()%s.sh.max_num_merge_cand;
        f.merge=rnd()&1;f.dir=rnd()%3;f.mvp=rnd()&1;f.ref=rnd()%3;
        f.merged=(MvField){0};f.merged.pred_flag=rnd()%4;
        for(int j=0;j<2;j++) {
            s.sh.nb_refs[j]=rnd()%4;f.merged.ref_idx[j]=rnd()%3;
            f.delta[j]=(Mv){rnd(),rnd()};f.base[j]=(Mv){rnd(),rnd()};f.merged.mv[j]=(Mv){rnd(),rnd()};
            for(int i=0;i<3;i++) {
                lists[j].ref[i]=rnd()%7?&refs[j][i]:NULL;
                refs[j][i].f=rnd()%11?&frame[1+3*j+i]:NULL;
                s.sh.luma_weight_l0[i]=rnd();s.sh.luma_weight_l1[i]=rnd();
                s.sh.luma_offset_l0[i]=rnd();s.sh.luma_offset_l1[i]=rnd();
                for(int c=0;c<2;c++) {
                    s.sh.chroma_weight_l0[i][c]=rnd();s.sh.chroma_weight_l1[i][c]=rnd();
                    s.sh.chroma_offset_l0[i][c]=rnd();s.sh.chroma_offset_l1[i][c]=rnd();
                }
            }
        }
        int entry=(y>>3)*(W/8)+(x>>3);skip[entry]=rnd()%3==0;
        PredictionUnit base,after[2];memset(&base,0x3c,sizeof(base));base.merge_flag=rnd()&1;
        memset(grid,0xa7,sizeof(grid));used[0]=used[1]=0;
        for(phase=0;phase<2;phase++) {
            pic.tab_mvf=grid[phase];lc.pu=base;
            if(phase) ff_vive_prediction_unit(&lc,&layer,&pp,&sp,x,y,w,h,log,part,0);
            else hls_prediction_unit(&lc,&layer,&pp,&sp,x,y,w,h,log,part,0);
            after[phase]=lc.pu;
        }
        if(memcmp(grid[0],grid[1],sizeof(grid[0])) || memcmp(&after[0],&after[1],sizeof(base)) ||
           used[0]!=used[1] || memcmp(events[0],events[1],used[0]*sizeof(int64_t))) {
            fprintf(stderr,"trial=%d merge=%d skip=%d direction=%d flags=%d events=%u/%u\n",
                    trial,f.merge,skip[entry],f.dir,f.merged.pred_flag,used[0],used[1]);
            return 1;
        }
    }
    puts("6500 stock/Surface inter prediction-unit paths matched");
    return 0;
}
