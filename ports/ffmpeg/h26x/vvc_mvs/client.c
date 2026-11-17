/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <string.h>
#include "libavcodec/vvc/mvs.h"
#include "libavutil/log.h"

__typeof__(ff_vvc_mvp_ibc) stock_ff_vvc_mvp_ibc;
__typeof__(ff_vvc_luma_mv_merge_ibc) stock_ff_vvc_luma_mv_merge_ibc;
__typeof__(ff_vvc_update_hmvp) stock_ff_vvc_update_hmvp;
__typeof__(ff_vvc_get_mvf) stock_ff_vvc_get_mvf;
typedef struct ObservedNeighbour { int x, y, before, first, cached; } ObservedNeighbour;
void stock_neighbours(const VVCLocalContext *, int, ObservedNeighbour[7]);
void vive_neighbours(const VVCLocalContext *, int, ObservedNeighbour[7]);
enum { GRID=32, SIDE=GRID*4 };
static VVCFrameContext fc;
static VVCLocalContext lc;
static CodingUnit cu;
static EntryPoint ep;
static VVCPPS pps;
static VVCSPS sps;
static H266RawSPS raw;
static uint8_t coded[GRID*GRID];
static MvField grid[GRID*GRID];
static unsigned seed = 0x3366baa5;
static unsigned next(void) { seed ^= seed<<13; seed ^= seed>>17; return seed ^= seed<<5; }
static MvField field(unsigned i)
{
    const uint8_t flags[] = {PF_INTRA,PF_L0,PF_L1,PF_BI,PF_IBC,PF_PLT};
    MvField f = {0};
    f.pred_flag = flags[i % FF_ARRAY_ELEMS(flags)];
    for (int l=0; l<2; l++) {
        f.mv[l] = (Mv){(int)(next()%262144)-131072, (int)(next()%2048)-1024};
        f.ref_idx[l] = next()%5-1;
    }
    f.hpel_if_idx = next()&1; f.bcw_idx = next()%5; f.ciip_flag = next()&1;
    return f;
}
static void block(unsigned trial)
{
    const uint8_t modes[] = {MODE_INTRA,MODE_INTER,MODE_INTER,MODE_PLT,MODE_IBC};
    cu.x0 = (trial&7) ? (next()%25)*4 : 0; cu.y0 = (trial&15) ? (next()%25)*4 : 0;
    cu.cb_width = 4 << (next()%3); cu.cb_height = 4 << (next()%3);
    sps.ctb_log2_size_y = 5 + (trial&1);
    sps.ctb_size_y = 1 << sps.ctb_log2_size_y;
    sps.log2_parallel_merge_level = 2 + trial%4;
    sps.min_cb_log2_size_y = 2 + ((trial>>1)&1);
    pps.min_cb_width = pps.min_cb_height = SIDE >> sps.min_cb_log2_size_y;
    raw.sps_entropy_coding_sync_enabled_flag = (trial>>2)&1;
    cu.pred_mode = modes[trial % FF_ARRAY_ELEMS(modes)];
    lc.ctb_left_flag = cu.x0 >= sps.ctb_size_y && (next()&1);
    lc.ctb_up_flag = cu.y0 >= sps.ctb_size_y && (next()&1);
    lc.ctb_up_left_flag = lc.ctb_up_flag && lc.ctb_left_flag;
    lc.ctb_up_right_flag = lc.ctb_up_flag && (next()&1);
    ff_vvc_set_neighbour_available(&lc,cu.x0,cu.y0,cu.cb_width,cu.cb_height);
    for (int i=0; i<12; i++) {
        coded[next()%(GRID*GRID)] = next()&7;
        const int cell = next()%(GRID*GRID); grid[cell] = field(next());
    }
}
static int ibc(Mv initial, Mv delta, int alias, int idx, int shift, int mvp, int *refused)
{
    Mv got[2]; int status[2];
    for (int k=0; k<2; k++) {
        Mv scratch=delta, *bv=&cu.pu.mi.mv[L0][0], *out=alias ? bv : &scratch;
        *bv = alias ? delta : initial;
        if (mvp) status[k]=(k ? ff_vvc_mvp_ibc : stock_ff_vvc_mvp_ibc)(&lc,idx,shift,out);
        else status[k]=(k ? ff_vvc_luma_mv_merge_ibc : stock_ff_vvc_luma_mv_merge_ibc)(&lc,idx,out);
        got[k]=*out;
    }
    *refused += status[0] != 0;
    return status[0]==status[1] && got[0].x==got[1].x && got[0].y==got[1].y;
}
int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    lc.fc=&fc; lc.cu=&cu; lc.ep=&ep; fc.ps.pps=&pps; fc.ps.sps=&sps; sps.r=&raw;
    pps.width=pps.height=lc.end_of_tiles_x=SIDE; pps.min_pu_width=pps.min_pu_height=GRID;
    fc.tab.mvf=grid; fc.tab.cb_width[0]=coded;
    for (int i=0; i<GRID*GRID; i++) { coded[i]=(next()&7)!=0; grid[i]=field(i); }
    unsigned ns=0, vectors=0, history=0, addrs=0;
    int refused=0;
    for (unsigned t=0; t<4096; t++) {
        block(t);
        MvField *current=grid + (cu.y0>>2)*GRID + (cu.x0>>2);
        for (int mer=0; mer<2; mer++) {
            ObservedNeighbour a[7],b[7]; stock_neighbours(&lc,mer,a); vive_neighbours(&lc,mer,b);
            if (memcmp(a,b,sizeof(a))) { fprintf(stderr,"neighbours %u MER %d\n",t,mer); return 1; }
            ns += 7;
        }
        int x=cu.y0 ? cu.x0-4 : cu.x0;
        if (stock_ff_vvc_get_mvf(&fc,x,cu.y0) != ff_vvc_get_mvf(&fc,x,cu.y0)) return 1;
        addrs++;
        ep.num_hmvp=next()%6; ep.num_hmvp_ibc=next()%6;
        for (int i=0; i<5; i++) {
            ep.hmvp[i]=(t>>i)&1 ? *current : field(next());
            ep.hmvp_ibc[i]=(t>>i)&1 ? *current : field(next());
            ep.hmvp_ibc[i].mv[1].x++; ep.hmvp[i].bcw_idx^=1;
        }
        if (cu.x0 && cu.y0 && (t&3)) {
            MvField *left=grid+((cu.y0+cu.cb_height-1)>>2)*GRID+((cu.x0-1)>>2);
            MvField *top=grid+((cu.y0-1)>>2)*GRID+((cu.x0+cu.cb_width-1)>>2);
            left->pred_flag=top->pred_flag=PF_IBC;
            if (t&1) top->mv[0]=left->mv[0];
            if (ep.num_hmvp_ibc) ep.hmvp_ibc[ep.num_hmvp_ibc-1].mv[0]=top->mv[0];
        }
        const EntryPoint before=ep;
        stock_ff_vvc_update_hmvp(&lc,&cu.pu.mi); const EntryPoint expected=ep; ep=before;
        ff_vvc_update_hmvp(&lc,&cu.pu.mi);
        if (ep.num_hmvp!=expected.num_hmvp || ep.num_hmvp_ibc!=expected.num_hmvp_ibc ||
            memcmp(ep.hmvp,expected.hmvp,sizeof(ep.hmvp)) || memcmp(ep.hmvp_ibc,expected.hmvp_ibc,sizeof(ep.hmvp_ibc))) {
            fprintf(stderr,"history %u\n",t); return 1;
        }
        history++; cu.pred_mode=MODE_IBC;
        Mv bv={12,(int)(next()%4096)-2048}, delta={(int)(next()%4096)-2048,(int)(next()%4096)-2048};
        for (int i=0; i<6; i++) for (int m=0; m<2; m++) {
            if (!ibc(bv,delta,t&1,i,t%7,m,&refused)) { fprintf(stderr,"IBC %u index %d MVP %d\n",t,i,m); return 1; }
            vectors++;
        }
    }
    printf("%u neighbour states, %u IBC vectors (%d refused), %u history tables and %u grid addresses matched\n",ns,vectors,refused,history,addrs);
    return 0;
}
