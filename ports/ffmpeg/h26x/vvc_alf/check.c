/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/vvc/dsp.h"
#include "vvc_alf_adapter.h"

static unsigned seed=12735,count;
static unsigned next(void){seed=1664525*seed+1013904223;return seed>>10;}
static void equal(const void *a,const void *b,size_t n,const char *op,int depth,int vb,int size)
{
    count++;
    if(memcmp(a,b,n)){fprintf(stderr,"%s mismatch depth=%d boundary=%d size=%d\n",op,depth,vb,size);exit(1);}
}

int main(void)
{
    enum { PITCH=53, ROWS=49, GRAD=20*20*4, BLOCKS=16, FILTERS=64*12 };
    static uint16_t pixels[PITCH*ROWS],first[PITCH*ROWS],second[PITCH*ROWS];
    static int g[GRAD],g2[GRAD],cl[BLOCKS],cl2[BLOCKS],tr[BLOCKS],tr2[BLOCKS];
    static int16_t filters[FILTERS],fo[12*BLOCKS],f2[12*BLOCKS],co[12*BLOCKS],c2[12*BLOCKS],cc[7];
    static uint8_t lim[25*12],map[25];
    av_force_cpu_flags(0);
    for(int depth=8;depth<=12;depth+=2){
        int unit=depth==8?1:2,maximum=(1<<depth)-1;
        VVCDSPContext stock;
        ff_vvc_dsp_init(&stock,depth);
        VVCALFDSPContext v=stock.alf;
        ff_vive_vvc_alf_init(&v,depth);
        for(int rev=0;rev<2;rev++)
        for(int w=4;w<=16;w+=4)
        for(int h=4;h<=16;h+=4)
        for(int vb=-1;vb<=h+4;vb++){
            const int origin=(6+(rev?36:4)*PITCH)*unit;
            int stride=PITCH*unit*(rev?-1:1);
            for(int i=0;i<PITCH*ROWS;i++){
                unsigned val=next()&maximum;
                if(unit==1)((uint8_t*)pixels)[i]=val;else pixels[i]=val;
                val=next()&maximum;
                if(unit==1)((uint8_t*)first)[i]=val;else first[i]=val;
            }
            memset(cl,0xb7,sizeof(cl));memcpy(cl2,cl,sizeof(cl));memset(tr,0xd7,sizeof(tr));memcpy(tr2,tr,sizeof(tr));
            memset(g,0xa9,sizeof(g));memcpy(g2,g,sizeof(g));
            const uint8_t *source=(uint8_t*)pixels+origin;
            stock.alf.classify(cl,tr,source,stride,w,h,vb,g);
            v.classify(cl2,tr2,source,stride,w,h,vb,g2);
            equal(g,g2,sizeof(g),"gradient",depth,vb,w);
            equal(cl,cl2,sizeof(cl),"class",depth,vb,w);equal(tr,tr2,sizeof(tr),"transpose",depth,vb,w);
            for(int i=0;i<FILTERS;i++)filters[i]=(int)(next()%128)-64;
            for(int i=0;i<25;i++)map[i]=next()%64;
            for(int i=0;i<25*12;i++)lim[i]=next()&3;
            memset(fo,0x80,sizeof(fo));memcpy(f2,fo,sizeof(fo));memset(co,0xc0,sizeof(co));memcpy(c2,co,sizeof(co));
            stock.alf.recon_coeff_and_clip(fo,co,cl,tr,w*h/16,filters,lim,map);
            v.recon_coeff_and_clip(f2,c2,cl,tr,w*h/16,filters,lim,map);
            equal(fo,f2,sizeof(fo),"coeff",depth,vb,w);equal(co,c2,sizeof(co),"clip",depth,vb,w);
            for(int mode=0;mode<2;mode++){
                memcpy(second,first,sizeof(first));
                stock.alf.filter[mode]((uint8_t*)first+origin,stride,source,stride,w,h,fo,co,vb);
                v.filter[mode]((uint8_t*)second+origin,stride,source,stride,w,h,fo,co,vb);
                equal(first,second,sizeof(first),"luma/chroma",depth,vb,w);
            }
            for(int i=0;i<7;i++)cc[i]=(int)(next()%63)-31;
            for(int hx=0;hx<2;hx++)for(int hy=0;hy<2;hy++){
                memcpy(second,first,sizeof(first));
                stock.alf.filter_cc((uint8_t*)first+origin,stride,source,stride,w,h,hx,hy,cc,vb);
                v.filter_cc((uint8_t*)second+origin,stride,source,stride,w,h,hx,hy,cc,vb);
                equal(first,second,sizeof(first),"cross component",depth,vb,w);
            }
        }
    }
    printf("%u ALF pixel, class, gradient and coefficient comparisons matched stock\n",count);
}
