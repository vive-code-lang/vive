/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "config.h"
#include "libavutil/avassert.h"
#include "libavutil/error.h"
#include "libavcodec/aac/aacdec_usac_mps212.h"
#include <stdio.h>
#include <string.h>
#include "stock_index.inc"
#include "index_adapter.h"

static uint32_t rng = 0x9724d11c;
static uint32_t sample(void)
{
    rng ^= rng << 13;
    rng ^= rng >> 17;
    return rng ^= rng << 5;
}
static int16_t datum(int type, unsigned at)
{
    static const int16_t edges[] = {
        INT16_MIN,-421,-420,-16,-15,-14,-7,-1,0,1,7,8,14,15,16,420,421,INT16_MAX
    };
    if (at % 3 == 0)
        return edges[sample() % FF_ARRAY_ELEMS(edges)];
    if (at % 3 == 1)
        return (int16_t)sample();
    return type == MPS_ICC ? (int16_t)(sample()%8) : (int16_t)((int)(sample()%31)-15);
}

static int strides(void)
{
    int histories=0;
    for (int first=0;first<=MPS_MAX_PARAM_BANDS;first++)
        for (int last=first;last<=MPS_MAX_PARAM_BANDS;last++)
            for (int id=0;id<FF_ARRAY_ELEMS(stride_table);id++) {
                int16_t a[MPS_MAX_PARAM_BANDS+1],b[MPS_MAX_PARAM_BANDS+1];
                memset(a,0x49,sizeof(a));memcpy(b,a,sizeof(a));
                int expected=original_strides(a,stride_table[id],first,last);
                int got=get_freq_strides(b,stride_table[id],first,last);
                if (expected!=got || memcmp(a,b,sizeof(a))) {
                    fprintf(stderr,"stride %d interval %d..%d: %d/%d\n",stride_table[id],first,last,expected,got);
                    return -1;
                }
                histories++;
            }
    return histories;
}

int main(void)
{
    int stride_cases=strides();
    if (stride_cases<0) return 1;
    unsigned errors=0,extended=0,coarse=0,interpolated=0;
    for (unsigned scenario=0;scenario<24000;scenario++) {
        AACMPSLosslessData a={0},b;
        int da[MPS_MAX_PARAM_SETS][MPS_MAX_PARAM_BANDS],db[MPS_MAX_PARAM_SETS][MPS_MAX_PARAM_BANDS];
        int times[MPS_MAX_PARAM_SETS], type=scenario % 4;
        int first=sample()%29, last=first+(int)(sample()%(29-first));
        int sets=sample()%11, extend=sets>0 && sets<9 && (sample()&1);
        if (scenario<9*32) {
            sets=1+scenario%8; first=0; last=28; extend=scenario&1;
        }
        a.quant_coarse_prev=sample()&1;
        for (int j=0;j<MPS_MAX_PARAM_BANDS;j++) a.last_data[j]=datum(type,j);
        for (int i=0;i<MPS_MAX_PARAM_SETS;i++) {
            int mode=sample()%4;
            if (scenario<9*32) mode=scenario%4;
            if (scenario%24==1) mode=i%3==0?3:2;
            if (scenario%99==0 && i==1) mode=9;
            a.data_mode[i]=mode;
            a.freq_res[i]=sample()&3;
            a.coarse_quant[i]=sample()&1;
            a.coarse_quant_no[i]=(int16_t)sample();
            if (scenario%5==0) times[i]=1;
            else if (scenario%3==0) times[i]=50-5*i;
            else times[i]=(int)(sample()%61);
            for (int k=0;k<MPS_MAX_PARAM_BANDS;k++) a.data[i][k]=datum(type,i+k);
            if (i<sets) {coarse+=a.coarse_quant[i];interpolated+=mode==2;}
        }
        int def=datum(type,scenario);
        memset(da,0xa5,sizeof(da));memcpy(db,da,sizeof(da));b=a;
        int wanted=original_map(&a,type,da,def,first,last,sets,times,extend);
        int actual=ff_aac_map_index_data(&b,type,db,def,first,last,sets,times,extend);
        if (wanted!=actual || memcmp(&a,&b,sizeof(a)) || memcmp(da,db,sizeof(da))) {
            fprintf(stderr,"scenario=%u kind=%d range=%d..%d sets=%d extend=%d status=%d/%d history=%d dst=%d\n",
                    scenario,type,first,last,sets,extend,wanted,actual,memcmp(&a,&b,sizeof(a)),memcmp(da,db,sizeof(da)));
            return 1;
        }
        errors+=actual<0;
        extended+=extend && !actual;
    }
    printf("%d stride maps, 24000 complete decoder histories, %u matched refusals, %u successful extensions, "
           "%u coarse sets and %u interpolation requests\n",stride_cases,errors,extended,coarse,interpolated);
}
