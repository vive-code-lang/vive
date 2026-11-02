// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// The portable FFmpeg callbacks are the oracle for every output and scratch byte.
#include "config.h"
#include "config_components.h"
#undef ARCH_AARCH64
#undef ARCH_ARM
#undef ARCH_X86
#undef ARCH_PPC
#undef ARCH_RISCV
#define ARCH_AARCH64 0
#define ARCH_ARM 0
#define ARCH_X86 0
#define ARCH_PPC 0
#define ARCH_RISCV 0
#undef CONFIG_VP8_DECODER
#define CONFIG_VP8_DECODER 1
#include "libavcodec/vp8dsp.c"
#include <stdio.h>
static uint32_t step(uint32_t *s){*s^=*s<<13;*s^=*s>>17;*s^=*s<<5;return *s;}
static void motion(FILE *f,VP8DSPContext *dsp,int family,int trial){
    int w[]={4,16,8,16,8,8};int side=w[family],index=side==16?0:side==8?1:2;
    int fx=family<2?0:family==2?1+2*(trial%4):family==3?2+2*(trial%3):1+trial%7;
    int fy=family<4?0:1+(3*trial)%7,linear=family==5,layout=trial%4;
    int ss=(layout&1)?-64:64,ds=(layout&2)?-side:side;
    int origin=((ss>0?4:19)*64)+4,base=ds>0?0:side*(side-1);
    uint32_t seed=8801+family*19+trial*37,state=seed;
    uint8_t plane[64*24],dst[256],tmp[21*16];
    for(unsigned i=0;i<sizeof plane;++i)plane[i]=step(&state);
    memset(dst,0xa5,sizeof dst);memset(tmp,0xa5,sizeof tmp);
    int xt=fx?2-(fx&1):0,yt=fy?2-(fy&1):0;
    vp8_mc_func (*table)[3][3]=linear?dsp->put_vp8_bilinear_pixels_tab:dsp->put_vp8_epel_pixels_tab;
    table[index][yt][xt](dst+base,ds,plane+origin,ss,side,fx,fy);
    if(fx&&fy){
        int upper=linear?0:2-(fy&1),lower=linear?1:upper+1;
        table[index][0][xt](tmp,side,plane+origin-upper*ss,ss,side+upper+lower,fx,0);
    }
    uint8_t header[10]={family,side,fx,fy,linear,layout};AV_WL32(header+6,seed);
    fwrite(header,1,10,f);fwrite(dst,1,sizeof dst,f);fwrite(tmp,1,sizeof tmp,f);
}
static void transform(FILE *f,int family,int trial){
    int walsh=family>=3,distribution=family%3,only=(family==6||family==7);
    if(only){walsh=family==7;distribution=1;}
    int reverse=trial%2,stride=reverse?-32:32,origin=4+(reverse?96:0);
    union {uint8_t bytes[512];int16_t blocks[4][4][16];} image;int16_t coeff[16];uint32_t seed=8873+family*31+trial*23,state=seed;
    for(unsigned i=0;i<sizeof image;++i)image.bytes[i]=step(&state);
    for(int i=0;i<16;++i){
        int v=(int)(step(&state)%511)-255;
        coeff[i]=distribution==0?0:distribution==1?(i?0:v):(i%3==1?0:v);
    }
    uint8_t header[6]={family,reverse};AV_WL32(header+2,seed);
    if(walsh){
        (only?vp8_luma_dc_wht_dc_c:vp8_luma_dc_wht_c)(image.blocks,coeff);
    }else{
        (only?vp8_idct_dc_add_c:vp8_idct_add_c)(image.bytes+origin,coeff,stride);
    }
    fwrite(header,1,6,f);fwrite(image.bytes,1,sizeof image,f);fwrite(coeff,2,16,f);
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    FILE *m=fopen(argv[1],"wb"),*t=fopen(argv[2],"wb");
    if(!m||!t)return 3;
    VP8DSPContext dsp={0};ff_vp78dsp_init(&dsp);
    for(int i=0;i<6;++i)for(int j=0;j<8;++j)motion(m,&dsp,i,j);
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)transform(t,i,j);
    return fclose(m)||fclose(t);
}
