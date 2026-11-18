/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/ra144.h"
#include "libavutil/intreadwrite.h"
#include "libavutil/log.h"

bool vive_ra144_sqrt(uint64_t, uint64_t *);
bool vive_ra144_irms(const uint8_t *, size_t, uint64_t *);
bool vive_ra144_eval_refl(const uint8_t *,size_t,uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
bool vive_ra144_prepare(uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint8_t *,size_t,
                        uint8_t *,size_t,uint8_t *,size_t,uint64_t,uint64_t *);
bool vive_ra144_subblock(uint8_t *,size_t,const uint8_t *,size_t,uint64_t,uint64_t,uint64_t,
                         uint64_t,uint64_t,uint8_t *,size_t);
int ra144_trap_refl(int *, const int16_t *, AVCodecContext *);

static unsigned rng = 0x7c51731;
static int diagnostics;

static unsigned next(void) { return rng = rng*1664525u + 1013904223u; }
static void observe(void *ctx, int level, const char *fmt, va_list args)
{
    if (strstr(fmt, "Overflow. Broken sample?")) ++diagnostics;
}
static void same(uint64_t a,uint64_t b,const char *op,int i)
{
    if (a != b) {
        fprintf(stderr,"%s[%d]: stock %"PRIx64", Surface %"PRIx64"\n",op,i,a,b);
        exit(1);
    }
}

static void reflect(void)
{
    unsigned reasons[3] = {0};
    for (int t=0;t<4096;++t) {
        int16_t input[10]; uint8_t in[20]; uint8_t work[80], out[40]; int ref[10];
        for (int i=0;i<10;++i) {
            input[i] = t%4==0 ? 0 : t%4==1 ? (int)(next()%401)-200 :
                       t%4==2 ? (int)(next()%8192)-4096 : (int16_t)(next()>>16);
            AV_WL16(in+2*i,input[i]);
        }
        for (int trap=0;trap<2;++trap) {
            memset(ref,0xa5,sizeof(ref));memset(out,0xa5,sizeof(out));
            diagnostics = 0;
            int failed = trap ? ra144_trap_refl(ref,input,NULL) : ff_eval_refl(ref,input,NULL);
            int why = failed ? (diagnostics ? 1 : 2) : 0;
            uint64_t code;
            same(1,vive_ra144_eval_refl(in,sizeof(in),out,sizeof(out),work,sizeof(work),trap,&code),"reflect accepted",t);
            same(why,code,"reflection diagnostic",t);
            /* Even failed calls write the upper coefficients before returning. */
            for (int j=0;j<10;++j) same((uint32_t)ref[j],AV_RL32(out+4*j),"reflection",j);
            ++reasons[why];
        }
    }
    if (!reasons[0] || !reasons[1] || !reasons[2]) exit(2);
    printf("8192 reflection calls (success/top overflow/lower instability %u/%u/%u)\n",
           reasons[0],reasons[1],reasons[2]);
}

static void model_and_synthesis(void)
{
    static const int sizes[10]={6,5,5,4,4,3,3,3,3,2};
    RA144Context ref = {0};
    _Alignas(32) int16_t samples[48] = {0};
    uint8_t state[444] = {0}, input[80], coefs[80], levels[16], work[160];
    ref.lpc_coef[0]=ref.lpc_tables[0];ref.lpc_coef[1]=ref.lpc_tables[1];
    ff_audiodsp_init(&ref.adsp);
    for (unsigned i=0;i<8192;++i) {
        unsigned value=i<4096?i:(i==4096?UINT32_MAX:next());
        uint64_t sq, ir;
        same(1,vive_ra144_sqrt(value,&sq),"sqrt accepted",i);
        same((uint32_t)ff_t_sqrt(value),sq,"sqrt",i);
        for (int j=0;j<40;++j) {
            samples[j]=i==0?0:i==1?-32768:(int16_t)(next()>>16);
            AV_WL16(input+2*j,samples[j]);
        }
        same(1,vive_ra144_irms(input,80,&ir),"irms accepted",i);
        same((uint32_t)ff_irms(&ref.adsp,samples),ir,"irms",i);
    }
    unsigned warned=0, cleared=0;
    for (int frame=0;frame<512;++frame) {
        int refl[10], r[4], warnings=0; int16_t lpc[4][10]; uint64_t got;
        for (int j=0;j<10;++j) {
            unsigned k=(next()>>16)&((1u<<sizes[j])-1);
            refl[j]=ff_lpc_refl_cb[j][k]; AV_WL32(input+4*j,refl[j]);
        }
        unsigned energy=ff_energy_tab[(next()>>16)&31];
        ff_eval_coefs((int*)ref.lpc_coef[0],refl);
        ref.lpc_refl_rms[0]=ff_rms(refl);
        for (int j=0;j<3;++j) {
            int old=j==0 || (j==1 && energy<=ref.old_energy);
            unsigned gain=j==0?ref.old_energy:j==1?(unsigned)ff_t_sqrt(energy*ref.old_energy)>>12:energy;
            diagnostics=0;r[j]=ff_interp(&ref,lpc[j],j+1,old,gain);
            warnings|=!!diagnostics<<j;
        }
        r[3]=ff_rescale_rms(ref.lpc_refl_rms[0],energy);
        ff_int_to_int16(lpc[3],(const int*)ref.lpc_coef[0]);
        same(1,vive_ra144_prepare(state,sizeof(state),input,40,energy,coefs,sizeof(coefs),levels,sizeof(levels),
                                  work,sizeof(work),CONFIG_FTRAPV,&got),"prepare accepted",frame);
        same(warnings,got,"warning mask",frame);warned+=!!warnings;
        same(energy,AV_RL32(state),"old energy",frame);
        same(ref.lpc_refl_rms[0],AV_RL32(state+4),"old rms",frame);
        for (int j=0;j<10;++j) same(ref.lpc_coef[0][j],AV_RL32(state+8+4*j),"LPC state",j);
        for (int j=0;j<4;++j) {
            int adaptive=(frame+j)%17==0?0:((next()>>16)&127);
            int cb1=(next()>>16)&127,cb2=(next()>>16)&127,gain=(next()>>16)&255;
            for (int i=0;i<10;++i) same((uint16_t)lpc[j][i],AV_RL16(coefs+20*j+2*i),"subframe LPC",i);
            same((uint32_t)r[j],AV_RL32(levels+4*j),"subframe RMS",j);
            ff_subblock_synthesis(&ref,lpc[j],adaptive,cb1,cb2,r[j],gain);
            same(1,vive_ra144_subblock(state,sizeof(state),coefs+20*j,20,adaptive,cb1,cb2,
                                       (uint32_t)r[j],gain,work,80),"subblock accepted",j);
            int zero=1;
            for (int i=0;i<148;++i) same((uint16_t)ref.adapt_cb[i],AV_RL16(state+48+2*i),"adaptive book",i);
            for (int i=0;i<50;++i) {
                same((uint16_t)ref.curr_sblock[i],AV_RL16(state+344+2*i),"synthesis history",i);
                zero &= ref.curr_sblock[i]==0;
            }
            cleared+=zero;
        }
        ref.old_energy=energy;ref.lpc_refl_rms[1]=ref.lpc_refl_rms[0];
        unsigned *p=ref.lpc_coef[0];ref.lpc_coef[0]=ref.lpc_coef[1];ref.lpc_coef[1]=p;
    }
    printf("8192 roots and inverse RMS, 512 four-block preparations, 2048 persistent subblocks "
           "(%u preparation warnings, %u silent histories)\n",warned,cleared);
}

static void recovery(void)
{
    uint8_t state[444] = {0}, coeffs[80], rms[16], scratch[160], refl[40] = {0};
    uint64_t warnings;
    /* A caller restoring an out-of-range last LPC can trip each of the three
       interpolation diagnostics separately from a lower-order refusal. */
    AV_WL32(state, 37);
    AV_WL32(state+4, 111);
    AV_WL32(state+44, 32767);
    same(1,vive_ra144_prepare(state,sizeof(state),refl,sizeof(refl),31,coeffs,sizeof(coeffs),
                               rms,sizeof(rms),scratch,sizeof(scratch),0,&warnings),"recovery accepted",0);
    same(7,warnings,"all three interpolation diagnostics",0);
    same(32767,AV_RL16(coeffs+18),"first old filter",0);
    same(32767,AV_RL16(coeffs+38),"second old filter",0);
    same(0,AV_RL16(coeffs+58),"third current filter",0);

    /* An overflowing synthesis output resets all ten history words and the
       whole subblock, while the excitation book has already advanced. */
    RA144Context ref = {0};
    ff_audiodsp_init(&ref.adsp);
    int16_t filter[10] = {32767};
    memset(state,0,sizeof(state));memset(coeffs,0,sizeof(coeffs));
    AV_WL16(coeffs,filter[0]);
    for (int i=0;i<50;++i) { ref.curr_sblock[i]=12345; AV_WL16(state+344+2*i,12345); }
    ff_subblock_synthesis(&ref,filter,0,0,0,0,0);
    same(1,vive_ra144_subblock(state,sizeof(state),coeffs,20,0,0,0,0,0,scratch,80),"overflow accepted",0);
    for (int i=0;i<50;++i) {
        same(0,(uint16_t)ref.curr_sblock[i],"stock CELP reset",i);
        same(0,AV_RL16(state+344+2*i),"Surface CELP reset",i);
    }
    puts("three interpolation diagnostics and overflowing CELP reset matched");
}

int main(void)
{
    av_log_set_callback(observe);
    reflect();
    model_and_synthesis();
    recovery();
    return 0;
}
