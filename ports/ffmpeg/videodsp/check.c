/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/common.h"
#include "libavutil/cpu.h"
#include "libavcodec/videodsp.h"
#define ff_emulated_edge_mc_8 compare_edge8
#define ff_emulated_edge_mc_16 compare_edge16
#include "videodsp_adapter.h"
#undef ff_emulated_edge_mc_8
#undef ff_emulated_edge_mc_16

enum { SOURCE_PITCH=99, SOURCE_ROWS=78, PATCH_PITCH=86, PATCH_ROWS=74 };
static uint32_t seed=9307511;
static unsigned next(void) { seed=1664525*seed+1013904223; return seed>>8; }

int main(void)
{
    static uint16_t source[SOURCE_PITCH*SOURCE_ROWS], a[PATCH_PITCH*PATCH_ROWS], b[PATCH_PITCH*PATCH_ROWS];
    unsigned count=0;
    av_force_cpu_flags(0);
    for (int big=0; big<2; big++) {
        VideoDSPContext stock;
        ff_videodsp_init(&stock,big?16:8);
        int unit=1<<big;
        for(int i=0;i<SOURCE_PITCH*SOURCE_ROWS;i++) {
            if (big) source[i]=next(); else ((uint8_t*)source)[i]=next();
        }
        for(int i=0;i<3000;i++) {
            int width=1+next()%88, height=1+next()%71, w=1+next()%75, h=1+next()%65;
            int ss=unit*SOURCE_PITCH*(i&1?-1:1), ds=unit*PATCH_PITCH*(i&2?-1:1);
            int xx[]={0,width-1,width,width+100,-w+1,-w,-w-1024,(int)(next()%width)};
            int yy[]={0,height-1,height,height+512,-h+1,-h,-h-8192,(int)(next()%height)};
            int x=xx[(i/4)%8], y=yy[(i/32)%8];
            uint8_t *first=(uint8_t*)source+(ss<0?(height-1)*-ss:0);
            const uint8_t *src=(const uint8_t*)((uintptr_t)first+(uintptr_t)y*ss+((uintptr_t)x<<big));
            int origin=ds<0?(h-1)*-ds:0;
            memset(a,0xa7,sizeof(a)); memcpy(b,a,sizeof(a));
            if(i%197==0) width=0;
            if(i%223==0) height=0;
            stock.emulated_edge_mc((uint8_t*)a+origin,src,ds,ss,w,h,x,y,width,height);
            (big?compare_edge16:compare_edge8)((uint8_t*)b+origin,src,ds,ss,w,h,x,y,width,height);
            if(memcmp(a,b,sizeof(a))) {
                fprintf(stderr,"unit %d picture %dx%d window (%d,%d) %dx%d strides %d/%d\n",
                        unit,width,height,x,y,w,h,ss,ds);
                return 1;
            }
            count++;
        }
    }
    printf("%u stock/Surface rectangle and padding comparisons passed\n",count);
    return 0;
}
