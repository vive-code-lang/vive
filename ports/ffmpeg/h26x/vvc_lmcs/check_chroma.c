/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "config.h"
#include "libavcodec/vvc/dec.h"
#include "libavcodec/vvc/intra.h"
#include "vvc_lmcs_adapter.h"

static unsigned flags, queries;
static int above(void) {queries++;return flags & 1;}
static int left(void) {queries++;return flags & 2;}
#define ff_vvc_get_top_available(lc,x,y,size,plane) above()
#define ff_vvc_get_left_available(lc,x,y,size,plane) left()
#include "stock_chroma.inc"
bool ff_vive_lmcs_neighbours(uint64_t job,uint64_t x,uint64_t y,uint64_t *top,uint64_t *west)
{
    *top=above(); *west=left(); return true;
}

static uint32_t rng = 9819;
static uint32_t next(void) {rng=1664525*rng+1013904223;return rng >> 10;}

int main(void)
{
    static VVCFrameContext fc;
    static VVCLocalContext a,b;
    static VVCSPS sps;
    static VVCPPS pps;
    static AVFrame frame;
    static uint16_t pixels[75*74];
    fc.ps.sps=&sps;fc.ps.pps=&pps;fc.frame=&frame;
    a.fc=b.fc=&fc;
    pps.width=71;pps.height=69;
    enum { nw=9, nh=3 };
    unsigned count=0;
    for (int depth=8;depth<=12;depth+=2)
    for (int log=5;log<=7;log++)
    for (int r=0;r<2;r++)
    for (int hit=0;hit<2;hit++)
    for (int which=0;which<4;which++)
    for (int edge=0;edge<4;edge++) {
        int side=FFMIN(1<<log,64), unit=depth==8?1:2;
        int x=(edge&1)?side:0,y=(edge&2)?side:0;
        int pitch=75*unit, origin=r?(pps.height-1)*pitch:0;
        frame.data[0]=(uint8_t*)pixels+origin;
        frame.linesize[0]=r?-pitch:pitch;
        sps.ctb_size_y=1<<log;sps.pixel_shift=unit-1;
        for (int i=0;i<75*pps.height;i++) {
            unsigned v=next() & ((1u<<depth)-1);
            if(unit==1) ((uint8_t*)pixels)[i]=v;else pixels[i]=v;
        }
        VVCLMCS *m=&fc.ps.lmcs;
        m->min_bin_idx=1;m->max_bin_idx=14;
        for(int i=0;i<17;i++)m->pivot[i]=i*(1<<(depth-4));
        for(int i=0;i<16;i++)m->chroma_scale_coeff[i]=(i*647+next())%16000;
        flags=which & ((y?1:0)|(x?2:0));
        a.lmcs.x_vpdu=hit?x:-1;a.lmcs.y_vpdu=hit?y:-1;a.lmcs.chroma_scale=7159;
        b.lmcs=a.lmcs;
        int c[nw*nh],d[nw*nh];
        for(int i=0;i<nw*nh;i++)c[i]=i%4==0?-(1<<16):i%4==1?(1<<16):i%4==2?(int)next()%127:-(int)next()%127;
        memcpy(d,c,sizeof(c));
        queries=0;
        if(depth==8) stock_scale_8(&a,c,nw,nh,x+1,y+1);
        else if(depth==10)stock_scale_10(&a,c,nw,nh,x+1,y+1);
        else stock_scale_12(&a,c,nw,nh,x+1,y+1);
        unsigned observed=queries;queries=0;
        ff_vive_lmcs_coeffs(&b,d,nw,nh,x+1,y+1,depth);
        if (memcmp(c,d,sizeof(c)) || observed!=queries || a.lmcs.x_vpdu!=b.lmcs.x_vpdu ||
            a.lmcs.y_vpdu!=b.lmcs.y_vpdu || a.lmcs.chroma_scale!=b.lmcs.chroma_scale) {
            fprintf(stderr,"chroma mismatch depth=%d block=%d origin=%d,%d mask=%u hit=%d\n",
                    depth,side,x,y,flags,hit);
            return 1;
        }
        count++;
    }
    printf("%u stock/Surface chroma coefficient, neighbour and cache transitions matched\n",count);
}
