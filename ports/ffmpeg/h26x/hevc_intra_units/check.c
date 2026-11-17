/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/common.h"
#include "libavcodec/cabac_functions.h"
#include "libavcodec/hevc/hevcdec.h"
#include "stock_units.h"
#include "hevc_intra_units_adapter.h"

static uint32_t seed=114231;
static unsigned rnd(void) { seed=1664525u*seed+1013904223;return seed>>9; }

int main(void)
{
    enum { WIDTH=128,COUNT=32*32 };
    static HEVCContext dec[2];
    static HEVCLocalContext lc[2];
    static HEVCLayerContext layer[2];
    static HEVCFrame pic[2];
    static HEVCSPS sps;
    static MvField mv[2][COUNT];
    static uint8_t ipm[2][COUNT], input[200+AV_INPUT_BUFFER_PADDING_SIZE];
    unsigned steps=0;
    for(int a=0;a<2;a++) {
        lc[a].parent=&dec[a];dec[a].cur_frame=&pic[a];pic[a].tab_mvf=mv[a];
        layer[a].tab_ipm=ipm[a];
    }
    for(unsigned trial=0;trial<1500;trial++) {
        int ctb=4+rnd()%3, pu=2+rnd()%2, n=WIDTH>>pu, cells=n*n;
        sps.log2_min_pu_size=pu;sps.log2_ctb_size=ctb;
        sps.min_pu_width=sps.min_pu_height=n;sps.chroma_format_idc=trial%4;
        for(unsigned i=0;i<sizeof(input);i++) input[i]=rnd();
        input[0]&=127;
        if(ff_init_cabac_decoder(&lc[0].cc,input,200)<0) return 2;
        lc[1].cc=lc[0].cc;
        for(unsigned p=0;p<sizeof(lc[0].cabac_state);p++)
            lc[1].cabac_state[p]=lc[0].cabac_state[p]=rnd()%126;
        memset(&lc[0].pu,0x32,sizeof(lc[0].pu));lc[1].pu=lc[0].pu;
        for(int i=0;i<cells;i++) ipm[0][i]=ipm[1][i]=rnd()%35;
        for(unsigned i=0;i<sizeof(mv[0]);i++)
            ((uint8_t*)mv[0])[i]=((uint8_t*)mv[1])[i]=rnd();
        for(unsigned j=0;j<5;j++) {
            int log_cb=pu+1+rnd()%(ctb-pu), side=1<<log_cb, x=rnd()%(WIDTH/side)*side, y=rnd()%(WIDTH/side)*side;
            int split=(log_cb==pu+1)&&(rnd()&1),mode=rnd()&1 ? MODE_INTRA : MODE_INTER;
            int left=(x!=0)&&(rnd()&1),up=(y!=0)&&(rnd()&1), defaults=(j%3==0);
            for(int a=0;a<2;a++) {
                lc[a].ctb_left_flag=left;lc[a].ctb_up_flag=up;
                lc[a].cu.part_mode=split ? PART_NxN : PART_2Nx2N;
                lc[a].cu.pred_mode=mode;
            }
            if(defaults) {
                intra_prediction_unit_default_value(&lc[0],&layer[0],&sps,x,y,log_cb);
                ff_vive_hevc_default_pu(&lc[1],&layer[1],&sps,x,y,log_cb);
            } else {
                intra_prediction_unit(&lc[0],&layer[0],&sps,x,y,log_cb);
                ff_vive_hevc_pu(&lc[1],&layer[1],&sps,x,y,log_cb);
            }
            const CABACContext *a=&lc[0].cc,*b=&lc[1].cc;
            if(a->low!=b->low || a->range!=b->range || a->bytestream!=b->bytestream ||
               memcmp(lc[0].cabac_state,lc[1].cabac_state,sizeof(lc[0].cabac_state)) ||
               memcmp(&lc[0].pu,&lc[1].pu,sizeof(lc[0].pu)) ||
               memcmp(ipm[0],ipm[1],cells) || memcmp(mv[0],mv[1],cells*sizeof(MvField))) {
                fprintf(stderr,"trial=%u step=%u x=%d y=%d log=%d split=%d format=%d default=%d\n",
                        trial,j,x,y,log_cb,split,sps.chroma_format_idc,defaults);
                return 1;
            }
            steps++;
        }
    }
    printf("%u consecutive stock/Surface prediction-unit decisions matched\n",steps);
    return 0;
}
