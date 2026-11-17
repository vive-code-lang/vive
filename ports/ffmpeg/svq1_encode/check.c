/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "stock_vq.h"
#include "svq1_encode_adapter.h"

static uint32_t rng=0x96acbb1d;
static unsigned random_word(void){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
enum { ROWS=24, STRIDE=41, AREA=ROWS*STRIDE };

int main(void)
{
    static SVQ1EncContext ctx[2];
    const int thresholds[]={-1,0,1,16,64,1024,INT_MAX};
    const int lambdas[]={0,1,16,76,529,4096};
    uint8_t src[AREA], ref[AREA], result[2][AREA], payload[2][6][1024];
    unsigned cases=0, splits=0;
    av_force_cpu_flags(0);
    for(int k=0;k<2;k++)ff_svq1enc_init(&ctx[k].svq1encdsp);
    for(int t=0;t<840;t++) {
        int level=t%6,intra=(t/6)&1,threshold=thresholds[(t/12)%7],lambda=lambdas[(t/7)%6];
        int pattern=(t/3)%6;
        for(int i=0;i<AREA;i++) {
            int v=random_word()&255;
            src[i]=pattern==0?0:pattern==1?255:pattern==2?(i/STRIDE+i%STRIDE)*9:pattern==3?96:v;
            ref[i]=pattern==0?255:pattern==1?0:pattern==3?(i%2?224:32):(random_word()&255);
            result[0][i]=v;
        }
        memcpy(result[1],result[0],AREA);
        for(size_t i=0;i<sizeof(ctx[0].encoded_block_levels);i++)
            ((uint8_t*)ctx[0].encoded_block_levels)[i]=random_word();
        memcpy(ctx[1].encoded_block_levels,ctx[0].encoded_block_levels,sizeof(ctx[0].encoded_block_levels));
        int ret[2], lengths[2][6];
        for(int k=0;k<2;k++) {
            memset(payload[k],0x5a,sizeof(payload[k]));
            for(int l=0;l<6;l++){
                init_put_bits(&ctx[k].reorder_pb[l],payload[k][l],sizeof(payload[k][l]));
                put_bits(&ctx[k].reorder_pb[l],(t+l)%5,0);
            }
            ret[k]=(k?encode_block:original_block)(&ctx[k],src+STRIDE*2+3,ref+STRIDE*2+3,
                      result[k]+STRIDE*2+3,STRIDE,level,threshold,lambda,intra);
            for(int l=0;l<6;l++){lengths[k][l]=put_bits_count(&ctx[k].reorder_pb[l]);flush_put_bits(&ctx[k].reorder_pb[l]);}
        }
        if(ret[0]!=ret[1] || memcmp(result[0],result[1],AREA) || memcmp(lengths[0],lengths[1],sizeof(lengths[0]))
           || memcmp(ctx[0].encoded_block_levels,ctx[1].encoded_block_levels,sizeof(ctx[0].encoded_block_levels))) {
            fprintf(stderr,"level %d intra %d threshold %d lambda %d case %d scores %d/%d pixels %d lengths %d stages %d\n",level,intra,threshold,lambda,t,ret[0],ret[1],memcmp(result[0],result[1],AREA),memcmp(lengths[0],lengths[1],sizeof(lengths[0])),memcmp(ctx[0].encoded_block_levels,ctx[1].encoded_block_levels,sizeof(ctx[0].encoded_block_levels)));
            return 1;
        }
        for(int l=0;l<6;l++) {
            if(memcmp(payload[0][l],payload[1][l],(lengths[0][l]+7)/8))return 1;
            if(l<level && lengths[0][l]>(t+l)%5)splits++;
        }
        cases++;
    }
    printf("%u independent VQ tree cases matched every stage, bit length, payload, distortion and decoded block (%u split levels)\n",cases,splits);
    return 0;
}
