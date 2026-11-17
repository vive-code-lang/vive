/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/hevc/hevcdec.h"
#include "libavcodec/hevc/pred.h"
#include "hevc_intra_adapter.h"

static uint32_t rng = 2375231;
static unsigned next(void) { rng = rng * 1664525 + 1013904223; return rng >> 12; }

static unsigned comparisons;
static void pixels(void)
{
    static const int requested[] = {8, 9, 10, 12, 7, 11, 14};
    static const int pitches[] = {-40, 40, 3, 0};
    uint16_t top[70], left[70], a[40*36], b[40*36];
    for (unsigned d = 0; d < sizeof(requested)/sizeof(*requested); d++) {
        const int depth = d < 4 ? requested[d] : 8, unit = 1 + (depth > 8), max = (1 << depth) - 1;
        HEVCPredContext native, checked;
        ff_hevc_pred_init(&native, requested[d]); checked_hevc_pred_init(&checked, requested[d]);
        for (int i = 0; i < 70; i++) {
            unsigned high = i%3 ? next()&max : max, low = i%3 ? next()&max : 0;
            if (unit == 1) { ((uint8_t*)top)[i]=high; ((uint8_t*)left)[i]=low; }
            else { top[i]=high; left[i]=low; }
        }
        const uint8_t *t=(uint8_t*)top+unit, *l=(uint8_t*)left+unit;
        for (int log = 2; log <= 5; log++)
            for (int c = 0; c < 2; c++)
                for (int mode = 0; mode <= 34; mode++)
                    for (unsigned k=0; k<sizeof(pitches)/sizeof(*pitches); k++) {
                        const int pitch = pitches[k];
                        const int base = (pitch < 0 ? -((1<<log)-1)*pitch : 0)*unit;
                        uint8_t *ap=(uint8_t*)a+base, *bp=(uint8_t*)b+base;
                        memset(a,0xa7,sizeof(a)); memcpy(b,a,sizeof(a));
                        if (mode == 0) {
                            native.pred_planar[log-2](ap,t,l,pitch);
                            checked.pred_planar[log-2](bp,t,l,pitch);
                        } else if (mode == 1) {
                            native.pred_dc(ap,t,l,pitch,log,c);
                            checked.pred_dc(bp,t,l,pitch,log,c);
                        } else {
                            native.pred_angular[log-2](ap,t,l,pitch,c,mode);
                            checked.pred_angular[log-2](bp,t,l,pitch,c,mode);
                        }
                        if (memcmp(a,b,sizeof(a))) {
                            fprintf(stderr,"pixel depth=%d log=%d plane=%d mode=%d pitch=%d\n",depth,log,c,mode,pitch);
                            exit(1);
                        }
                        comparisons++;
                    }
    }
}

static unsigned morton(int x, int y)
{
    unsigned n=0;
    for (int i=0;i<5;i++)
        n |= ((x>>i)&1)<<(2*i) | ((y>>i)&1)<<(2*i+1);
    return n;
}

static void blocks(void)
{
    enum { W=120,H=104,PITCH=144 };
    static HEVCSPS sps;
    static HEVCPPS pps;
    static HEVCContext dec[2];
    static HEVCLocalContext lc[2];
    static HEVCFrame pic[2];
    static AVFrame frames[2];
    static uint16_t images[2][H*PITCH], seed[H*PITCH];
    static MvField store[(W/4+1)*(H/4+2)];
    static int zs[18*18];
    const int depths[] = {8,9,10,12};
    pps.sps=&sps;
    sps.width=W; sps.height=H;
    for (int a=0;a<2;a++) {
        lc[a].parent=&dec[a]; dec[a].cur_frame=&pic[a]; pic[a].f=&frames[a];
    }
    for (int d=0;d<4;d++) {
        int depth=depths[d], unit=1+(depth>8), max=(1<<depth)-1;
        ff_hevc_pred_init(&dec[0].hpc,depth);
        checked_hevc_pred_init(&dec[1].hpc,depth);
        for (int trial=0;trial<2000;trial++) {
            int log=2+next()%4, size=1<<log, chroma=next()%3, mode=next()%35;
            int format=1+next()%3, hs=chroma&&format!=3, vs=chroma&&format==1;
            int log_tb=2+next()%2, log_pu=2+next()%2, grid=64>>log_tb;
            int xs=size<<hs, ys=size<<vs, cell=1<<log_pu;
            int x = (next() % (W/xs))*xs, y = (next() % (H/ys))*ys;
            if (trial%5==0) x=0;
            if (trial%7==0) y=0;
            if (trial%11==0) x=(W/xs-1)*xs;
            if (trial%13==0) y=(H/ys-1)*ys;
            int dir = (trial & 2) ? -1 : 1, rows=H>>vs;
            int mask = trial%4 ? 31 : next()&31;
            mask &= (x ? 7 : 0) | (y ? 24 : 0);
            if (!x || !y) mask &= ~4;
            if (x+xs>=W) mask &= ~16;
            if (y+ys>=H) mask &= ~1;
            sps.hshift[chroma]=hs; sps.vshift[chroma]=vs; sps.chroma_format_idc=format;
            sps.tb_mask=grid-1; sps.log2_min_tb_size=log_tb; sps.log2_min_pu_size=log_pu;
            sps.min_pu_width=W/cell; sps.min_pu_height=H/cell;
            sps.intra_smoothing_disabled=!(trial%5);
            sps.strong_intra_smoothing_enabled=!!(trial&2);
            pps.constrained_intra_pred_flag=trial%43==0 ? 2 : trial&1;
            pps.min_tb_addr_zs_tab=zs; pps.min_tb_addr_zs=zs+grid+2;
            for (int yy=-1;yy<grid;yy++) for (int xx=-1;xx<grid;xx++)
                pps.min_tb_addr_zs[yy*(grid+1)+xx]=xx<0||yy<0 ? -1 : (int)morton(xx,yy);
            for (unsigned i=0;i<sizeof(store)/sizeof(*store);i++) store[i].pred_flag=1;
            MvField *tab=store+sps.min_pu_width+1;
            for (int i=0;i<sps.min_pu_width*sps.min_pu_height;i++)
                tab[i].pred_flag = trial%3 ? next()%3 : PF_INTRA;
            for (int i=0;i<rows*PITCH;i++) {
                unsigned v = trial%3 ? next()&max : ((i/PITCH)*2+i%PITCH)&max;
                if (unit==1) ((uint8_t*)seed)[i]=v; else seed[i]=v;
            }
            for (int a=0;a<2;a++) {
                lc[a].tu.intra_pred_mode=mode;
                lc[a].tu.intra_pred_mode_c=(mode+11)%35;
                const int available=trial%3==0 ? 2 : 1;
                lc[a].na=(NeighbourAvailable){.cand_bottom_left=!!(mask&1),.cand_left=mask&2 ? available : 0,
                           .cand_up_left=mask&4 ? available : 0,.cand_up=mask&8 ? available : 0,.cand_up_right=!!(mask&16)};
                pic[a].tab_mvf=tab;
                memcpy(images[a],seed,rows*PITCH*unit);
                frames[a].data[chroma]=(uint8_t*)images[a]+(dir<0?(rows-1)*PITCH*unit:0);
                frames[a].linesize[chroma]=dir*PITCH*unit;
                dec[a].hpc.intra_pred[log-2](&lc[a],&pps,x,y,chroma);
            }
            if (memcmp(images[0],images[1],rows*PITCH*unit)) {
                fprintf(stderr,"neighbors trial=%d depth=%d x=%d y=%d log=%d plane=%d format=%d mode=%d flags=%d tb=%d pu=%d constrained=%d\n",
                        trial,depth,x,y,log,chroma,format,mode,mask,log_tb,log_pu,trial&1);
                exit(1);
            }
            comparisons++;
        }
    }
}

int main(void)
{
    pixels(); blocks();
    printf("%u stock/Surface HEVC intra comparisons matched\n",comparisons);
    return 0;
}
