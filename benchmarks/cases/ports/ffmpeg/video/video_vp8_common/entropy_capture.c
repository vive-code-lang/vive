// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "config.h"
#include "config_components.h"
#undef CONFIG_VP8_DECODER
#define CONFIG_VP8_DECODER 1
#include "libavutil/internal.h"
#include "libavcodec/vp8.c"
#include <stdio.h>
static uint32_t rng=8088;
static uint32_t random_word(void){rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;}
static void emit_word(FILE *f,uint64_t v){for(int i=0;i<8;++i)fputc(v>>(8*i),f);}
static int capture(FILE *f,int family,int i){
    static VP8Context s;
    uint8_t packet[256],top[4],left[4],oldtop[4],oldleft[4],prob[16][3][11],expected[32];
    for(unsigned j=0;j<sizeof packet;++j)packet[j]=random_word();
    for(int j=0;j<4;++j){oldtop[j]=top[j]=random_word()%10;oldleft[j]=left[j]=random_word()%10;}
    for(int j=0;j<16;++j)memcpy(prob[j],vp8_token_default_probs[i%4][vp8_coeff_band[j]],33);
    int16_t coefficients[16];int16_t quant[2]={4+4*(i%5),8+3*(i%5)};
    VPXRangeCoder rc;
    if(ff_vpx_init_range_decoder(&rc,packet,sizeof packet)<0)return -1;
    for(int j=0;j<i%13;++j)(void)vpx_rac_get_prob(&rc,128);
    const uint8_t *start=rc.buffer;
    rc.end=start+128;
    uint32_t initial[3]={rc.high,rc.bits+16,rc.code_word};
    memset(expected,0xa5,sizeof expected);
    int first=i%2,context=i%3,value=0,shift=0;
    if(family<3){
        const uint8_t scan[16]={0,1,4,8,5,2,3,6,9,12,13,10,7,11,14,15};
        memcpy(coefficients,expected,sizeof coefficients);
        value=decode_block_coeffs(&rc,coefficients,prob,first,context,quant,scan,0);
        memcpy(expected,coefficients,sizeof expected);
        if((family==0&&value!=0)||(family==1&&(value==0||value>4))||(family==2&&value<=4))return 0;
        shift=5;
    }else if(family<5){
        VP8Macroblock mb={0};s.intra4x4_pred_mode_top=top;memcpy(s.intra4x4_pred_mode_left,left,4);
        decode_intra4x4_modes(&s,&rc,&mb,0,family==3,0);
        memcpy(expected,mb.intra4x4_pred_mode_mb,16);memcpy(left,s.intra4x4_pred_mode_left,4);
    }else{
        memcpy(prob,vp8_mv_default_prob[i%2],19);value=vp8_read_mv_component(&rc,(uint8_t*)prob);
        if((family==5&&value)||(family==6&&(!value||abs(value)>=8))||(family==7&&abs(value)<8))return 0;
        value&=65535;shift=16;
    }
    uint8_t header[6]={family,first,context,quant[0],quant[1],i%4};
    fwrite(header,1,6,f);fwrite(start,1,128,f);
    for(int j=0;j<3;++j)emit_word(f,initial[j]);
    fwrite(oldtop,1,4,f);fwrite(oldleft,1,4,f);fwrite(top,1,4,f);fwrite(left,1,4,f);
    fwrite(expected,1,32,f);
    emit_word(f,((uint64_t)rc.code_word<<32)|(uint32_t)(rc.bits+16));
    emit_word(f,((uint64_t)(rc.buffer-start)<<(shift+8))|((uint64_t)value<<8)|rc.high);
    return 1;
}
int main(int argc,char **argv){
    if(argc!=3)return 2;FILE *out=fopen(argv[1],"wb"),*tables=fopen(argv[2],"wb");if(!out||!tables)return 3;
    for(int t=0;t<4;++t)for(int j=0;j<16;++j)fwrite(vp8_token_default_probs[t][vp8_coeff_band[j]],1,33,tables);
    fwrite(vp8_mv_default_prob,1,38,tables);
    fwrite(vp8_pred4x4_prob_intra,1,900,tables);fwrite(vp8_pred4x4_prob_inter,1,9,tables);fwrite(vp8_pred4x4_tree,1,18,tables);
    for(int family=0;family<8;++family)for(int i=0;i<16;){int ok=capture(out,family,i);if(ok<0)return 1;i+=ok;}
    return fclose(out)||fclose(tables);
}
