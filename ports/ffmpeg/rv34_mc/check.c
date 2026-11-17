/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/rv34.h"
#include "libavcodec/threadprogress.h"

static MPVPicture refs[2];
static int waits[2][8][2], nw[2], side;
static void record_wait(const ThreadProgress *p, int row)
{
    waits[side][nw[side]][0] = p == &refs[1].progress;
    waits[side][nw[side]++][1] = row;
}
#define ff_thread_progress_await record_wait
#define rv34_mc_1mv stock_one
#define rv34_mc_2mv stock_two
#define rv34_mc_2mv_skip stock_skip
#include "stock_motion.h"
#undef rv34_mc_1mv
#undef rv34_mc_2mv
#undef rv34_mc_2mv_skip
#include "rv34_mc_adapter.h"

enum { PITCH=112, CPITCH=64, H=96, BSTRIDE=17 };
typedef struct Planes {
    uint8_t dst[3][24*PITCH], tmp[6][24*PITCH], edge[26*PITCH];
} Planes;
static uint32_t seed = 61193281;
static unsigned rnd(void) { seed=1664525*seed+1013904223; return seed>>8; }

int main(void)
{
    static RV34DecContext r[2];
    static AVCodecContext codec;
    static Planes p[2];
    static int16_t mv[2][BSTRIDE*BSTRIDE][2];
    static uint8_t src[2][3][PITCH*H];
    unsigned count=0, weighted=0, ordered=0;
    av_force_cpu_flags(0);
    for (size_t i=0; i<sizeof(src); i++) ((uint8_t*)src)[i]=rnd();
    for (int rv30=0; rv30<2; rv30++) {
        for (int k=0; k<2; k++) {
            MpegEncContext *s=&r[k].s;
            r[k].rv30=rv30;
            if (rv30) ff_rv30dsp_init(&r[k].rdsp); else ff_rv40dsp_init(&r[k].rdsp);
            ff_videodsp_init(&s->vdsp,8);
            s->avctx=&codec;
            s->b8_stride=BSTRIDE;
            s->last_pic.ptr=&refs[0]; s->next_pic.ptr=&refs[1];
            for (int dir=0; dir<2; dir++) s->cur_pic.motion_val[dir]=mv[dir];
        }
        for (int i=0; i<2400; i++) {
            const int kinds[]={RV34_MB_P_16x16,RV34_MB_P_16x8,RV34_MB_P_8x16,RV34_MB_P_8x8,
                               RV34_MB_B_DIRECT,RV34_MB_B_BIDIR,RV34_MB_P_8x8};
            int mode=i%7, kind=kinds[mode], small=mode==3 || mode==6;
            int w=(small || mode==2)?1:2, h=(small || mode==1)?1:2;
            int x=w==1?(rnd()&1)*8:0, y=h==1?(rnd()&1)*8:0;
            int dir=rnd()&1, width=i%16?20+rnd()%69:8, height=i%19?20+rnd()%65:8;
            int mx=rnd()%((width+15)/16), my=rnd()%((height+15)/16);
            int base=2*(mx+my*BSTRIDE);
            int scaled=i%3==0, w1=scaled?5:i%3==1?5565:8192;
            for (int a=0;a<2;a++)
                for (int j=0;j<4;j++)
                    for (int c=0;c<2;c++) {
                        int value=(int)(rnd()%57)-28;
                        if (i%5==0) value=(int16_t)rnd();
                        mv[a][base+(j&1)+(j>>1)*BSTRIDE][c]=value;
                    }
            memset(&p[0],rnd()&255,sizeof(p[0])); p[1]=p[0];
            memset(waits,0,sizeof(waits)); nw[0]=nw[1]=0;
            codec.active_thread_type=(i&1)?FF_THREAD_FRAME:0;
            for (side=0;side<2;side++) {
                RV34DecContext *a=&r[side];
                int reverse=(i>>1)&1;
                a->s.linesize=reverse?-PITCH:PITCH; a->s.uvlinesize=reverse?-CPITCH:CPITCH;
                a->s.sc.edge_emu_buffer=p[side].edge+reverse*25*PITCH;
                for (int c=0;c<3;c++) {
                    int pitch=c?CPITCH:PITCH;
                    a->s.last_pic.data[c]=src[0][c]+reverse*(H-1)*pitch;
                    a->s.next_pic.data[c]=src[1][c]+reverse*(H-1)*pitch;
                    a->s.dest[c]=p[side].dst[c]+reverse*23*pitch;
                }
                for (int dir=0;dir<2;dir++) a->tmp_b_block_y[dir]=p[side].tmp[dir]+reverse*23*PITCH;
                for (int c=0;c<4;c++) a->tmp_b_block_uv[c]=p[side].tmp[c+2]+reverse*23*CPITCH;
                a->s.mb_x=mx; a->s.mb_y=my; a->s.h_edge_pos=width; a->s.v_edge_pos=height;
                a->scaled_weight=scaled; a->weight1=w1; a->weight2=scaled?32-w1:16384-w1;
                if (mode<4)
                    (side?rv34_mc_1mv:stock_one)(a,kind,x,y,x/8+y/8*BSTRIDE,w,h,dir);
                else if (mode<6)
                    (side?rv34_mc_2mv:stock_two)(a,kind);
                else
                    (side?rv34_mc_2mv_skip:stock_skip)(a);
            }
            if (memcmp(&p[0],&p[1],sizeof(Planes)) || nw[0]!=nw[1] ||
                memcmp(waits[0],waits[1],sizeof(waits[0]))) {
                fprintf(stderr,"RV%d case %d mode %d origin %d,%d geometry %dx%d\n",rv30?30:40,i,mode,mx,my,width,height);
                return 1;
            }
            count++;
            weighted+=!rv30 && (mode==4 || mode==6) && w1!=8192;
            ordered+=nw[0];
        }
    }
    printf("%u macroblocks matched stock, including %u weighted compounds and %u thread dependencies\n",
           count,weighted,ordered);
    return 0;
}
