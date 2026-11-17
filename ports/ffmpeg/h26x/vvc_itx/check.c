/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavutil/cpu.h"
#include "libavcodec/vvc/dsp.h"
#include "libavcodec/vvc/itx_1d.h"
#include "vvc_itx_adapter.h"

static uint32_t rng=1241;
static int val(void)
{
    rng=1664525*rng+1013904223;
    return (int)(rng >> 16)-32768;
}

static unsigned cases;
static void equal(const char *op,const void *x,const void *y,size_t size,int a,int b,int c)
{
    ++cases;
    if (memcmp(x,y,size)) {
        fprintf(stderr,"%s case %d/%d/%d differs\n",op,a,b,c);
        exit(1);
    }
}

static const int8_t *basis(int kind,int size)
{
#define TABLE(S) case S: return kind==1 ? &ff_vvc_dst7_##S##x##S[0][0] : &ff_vvc_dct8_##S##x##S[0][0]
    if (!kind) return NULL;
    switch (size) { TABLE(4); TABLE(8); TABLE(16); TABLE(32); }
#undef TABLE
    return NULL;
}

int main(void)
{
    av_force_cpu_flags(0);
    for (int depth=8;depth<=12;depth+=2) {
        VVCDSPContext stock, checked;
        ff_vvc_dsp_init(&stock,depth); checked=stock;
        ff_vive_vvc_itx_init(&checked.itx,depth);
        for (int log=1;log<=6;log++) {
            int n=1<<log;
            for (int kind=0;kind<3;kind++) {
                if (kind && (n==2||n==64)) continue;
                for (int nz=0;nz<=FFMIN(kind ? 16:32,n);nz++)
                for (int stride=-3;stride<=3;stride+=2) {
                    int a[192],b[192];
                    for (int k=0;k<192;k++) a[k]=val();
                    memcpy(b,a,sizeof(a));
                    int origin=stride<0?(n-1)*-stride:0;
                    stock.itx.itx[kind][log-1](a+origin,stride,nz);
                    ff_vive_vvc_line(b+origin,stride,nz,n,basis(kind,n));
                    equal("line",a,b,sizeof(a),kind,n,nz);
                }
            }
        }
        for (int wide=0;wide<2;wide++) {
            const int n=wide?48:16;
            for (int mode=-1;mode<95;mode++)
            for (int idx=1;idx<=2;idx++)
            for (int nz=8;nz<=16;nz+=8) {
                int src[16],a[48],b[48];
                for(int k=0;k<16;k++)src[k]=val();
                ff_vvc_inv_lfnst_1d(a,src,nz,n,mode,idx,15);
                ff_vive_vvc_lfnst(b,src,nz,n,mode,idx,15);
                equal("lfnst",a,b,n*4,mode,idx,nz);
            }
        }
        for (int w=2;w<=16;w*=2)
        for (int h=2;h<=16;h*=2)
        for (int variant=0;variant<4;variant++) {
            int a[256],b[256],c[256],d[256],e[256],f[256],src[256];
            for(int i=0;i<w*h;i++){a[i]=val();c[i]=val();e[i]=val();src[i]=val();}
            size_t bytes=w*h*sizeof(int);
            memcpy(b,a,bytes);
            stock.itx.transform_bdpcm(a,w,h,variant&1,13+variant);
            checked.itx.transform_bdpcm(b,w,h,variant&1,13+variant);
            equal("bdpcm",a,b,bytes,w,h,variant);
            int in_place=variant&1, sign=variant&2?-1:1;
            stock.itx.pred_residual_joint(a,in_place?a:src,w,h,sign,variant&1);
            checked.itx.pred_residual_joint(b,in_place?b:src,w,h,sign,variant&1);
            equal("joint",a,b,bytes,w,h,variant);
            memcpy(d,c,bytes);memcpy(f,e,bytes);
            stock.itx.adaptive_color_transform(a,c,e,w,h);
            checked.itx.adaptive_color_transform(b,d,f,w,h);
            equal("ACT-Y",a,b,bytes,w,h,variant);equal("ACT-U",c,d,bytes,w,h,variant);
            equal("ACT-V",e,f,bytes,w,h,variant);
            uint16_t px[18*16],py[18*16];
            for(int i=0;i<18*16;i++)px[i]=depth==8?val():((uint16_t)val()&((1<<depth)-1));
            memcpy(py,px,sizeof(px));
            int pitch=18*(depth==8?1:2), off=variant&1?(h-1)*pitch:0;
            stock.itx.add_residual((uint8_t *)px+off,src,w,h,(variant&1)?-pitch:pitch);
            checked.itx.add_residual((uint8_t *)py+off,src,w,h,(variant&1)?-pitch:pitch);
            equal("residual",px,py,sizeof(px),w,h,variant);
        }
    }
    printf("%u VVC transform and reconstruction cases matched the pinned codec\n",cases);
    return 0;
}
