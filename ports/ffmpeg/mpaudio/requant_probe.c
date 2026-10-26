/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/mpegaudiodata.h"
#include "libavcodec/mpegaudiodsp.h"
#include "libavcodec/mpegaudio_tablegen.h"
#define SUINT unsigned int
#include "pinned_unscale.h"

extern bool vive_mp3_requant_fixed(const uint8_t *,size_t,const uint8_t *,size_t,const uint8_t *,size_t,
    const uint8_t *,size_t,const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t,uint64_t *);

static uint32_t word(const uint8_t *p,unsigned big)
{
    uint32_t v=0;
    for(unsigned j=0;j<4;++j)v|=(uint32_t)p[big?3-j:j]<<(8*j);
    return v;
}
static void put16(uint8_t *p,int v,unsigned big)
{
    uint16_t w=(uint16_t)v;p[big?1:0]=(uint8_t)w;p[big?0:1]=(uint8_t)(w>>8);
}
static bool requant(const uint8_t *q,const uint8_t *e,const uint8_t *t,uint8_t *work,uint8_t *out,
                    size_t cap,unsigned big,unsigned pairs,uint64_t *n)
{
    return vive_mp3_requant_fixed(q,1152,e,1152,t,32768,t+32768,32828,t+65596,131312,
                                  work,2304,out,cap,pairs,big,n);
}
int main(int argc,char **argv)
{
    if(argc!=3)return 2;
    uint8_t *tables=malloc(196908+1280);
    if(!tables)return 2;
    MPADSPContext dsp; ff_mpadsp_init(&dsp);
    mpegaudio_tableinit();ff_mpegaudiodec_common_init_static();
    unsigned grans=0,invalid=0;
    for(unsigned big=0;big<2;++big){
        FILE *f=fopen(argv[big+1],"rb"); if(!f || fread(tables,1,196908+1280,f)!=196908+1280 || fclose(f))return 2;
        for(unsigned i=0;i<8192;++i)if(word(tables+4*i,big)!=expval_table_fixed[i/16][i%16])return 3;
        for(unsigned i=0;i<TABLE_4_3_SIZE;++i)
            if((int8_t)tables[32768+i]!=ff_table_4_3_exp[i] || word(tables+65596+4*i,big)!=ff_table_4_3_value[i])return 3;
        for(unsigned i=0;i<320;++i)
            if(word(tables+196908+4*i,big)!=(uint32_t)ff_mdct_win_fixed[i/40][i%40])return 3;
        uint8_t q[1152],e[1152],work[2304],out[2312];int exps[576],qs[576];uint64_t written;
        memset(out,0xa7,sizeof out);
        for(unsigned group=0;group<128;++group){
            unsigned pairs=(group*53)%289;
            for(unsigned i=0;i<576;++i){
                unsigned n=group*576+i, phase=n&3;
                unsigned mag=group<58?15+(n/4)%8192:(i*13+group)%16;
                unsigned expo=(64+4*((n/16+i%7)%110)+phase)%512;
                int signedExp=(i%19==0 && mag>=15 && i>=2*pairs)?-12:(int)expo;
                qs[i]=(n&4)?-(int)mag:(int)mag;
                exps[i]=signedExp;put16(q+2*i,qs[i],0);put16(e+2*i,signedExp,big);
            }
            /* Do not leave a negative pair-shared exponent on small magnitudes. */
            for(unsigned i=0;i<576;++i)if(i<2*pairs){exps[i]&=511;put16(e+2*i,exps[i],big);}
            if(!requant(q,e,tables,work,out+4,2304,big,pairs,&written) || written!=576)return 4;
            for(unsigned i=0;i<576;++i){
                unsigned mag=(unsigned)abs(qs[i]);int power=exps[i<2*pairs?(i&~1U):i];
                uint32_t v=mag>=15?(uint32_t)l3_unscale((int)mag,power):expval_table_fixed[power][mag];
                if(qs[i]<0)v=0-v;
                if(word(out+4+4*i,big)!=v){fprintf(stderr,"group=%u slot=%u mag=%u exp=%d actual=%08x expected=%08x\n",group,i,mag,power,word(out+4+4*i,big),v);return 5;}
            }
            if(word(out,big)!=UINT32_C(0xa7a7a7a7) || word(out+2308,big)!=UINT32_C(0xa7a7a7a7))return 6;
            ++grans;
        }
        for(unsigned test=0;test<4;++test){
            memset(q,0,sizeof q);memset(e,0,sizeof e);memset(out,0xb5,sizeof out);written=UINT64_MAX;
            if(test==0)put16(q+1150,8207,0);
            if(test==1){put16(q+1150,1,0);put16(e+1150,512,big);}
            if(requant(q,e,tables,work,out+4,test==2?2303:2304,big,test==3?289:0,&written) || written!=UINT64_MAX)return 7;
            for(unsigned j=0;j<sizeof out;++j)if(out[j]!=0xb5)return 7;
            ++invalid;
        }
    }
    free(tables);
    printf("{\"granules\":%u,\"spectral_words\":%u,\"guarded_refusals\":%u,\"power_table_bytes_per_order\":196908,\"window_bytes_per_order\":1280}\n",grans,grans*576,invalid);
}
