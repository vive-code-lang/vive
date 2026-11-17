/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/mpegvideoenc.h"
#include "libavcodec/ratecontrol.h"
#include "libavutil/eval.h"
#include "libavutil/intfloat.h"

static MPVMainEncContext encoder;
static AVCodecContext codec;
static RateControlEntry entry;
static RcOverride overrides[4];
static uint32_t rng=126203;
static uint64_t constants[21];
static char messages[4096];
static size_t used;
static int impl, evals, trial;

static double observe(AVExpr *expr, const double *values, void *opaque)
{
    if(opaque!=&entry)abort();
    evals++;
    if(!impl)memcpy(constants,values,sizeof(constants));
    else if(memcmp(constants,values,sizeof(constants))){
        for(int i=0;i<21;i++)if(constants[i]!=av_double2int(values[i]))
            fprintf(stderr,"case %d constant[%d] stock=%016"PRIx64" Surface=%016"PRIx64"\n",
                    trial,i,constants[i],av_double2int(values[i]));
        abort();
    }
    return av_expr_eval(expr,values,opaque);
}
#define av_expr_eval observe
#define qp2bits original_qp2bits
#define bits2qp original_bits2qp
#define qp2bits_cb original_qp2bits_cb
#define bits2qp_cb original_bits2qp_cb
#define get_qscale original_get_qscale
#include "stock_equation.h"
#undef qp2bits
#undef bits2qp
#undef qp2bits_cb
#undef bits2qp_cb
#undef get_qscale
#include "equation_adapter.h"
#undef av_expr_eval

static void log_message(void *ctx,int level,const char *fmt,va_list va)
{
    int room=sizeof(messages)-used;
    int n=snprintf(messages+used,room,"%c/%d/%016"PRIx64" ",ctx==&codec?'C':!ctx?'-':'?',level,
                   av_double2int(encoder.rc_context.pass1_rc_eq_output_sum));
    if(n<0||n>=room)abort();
    used+=n;room-=n;n=vsnprintf(messages+used,room,fmt,va);
    if(n<0||n>=room)abort();
    used+=n;
}
static uint32_t sample(void)
{
    rng^=rng<<13;rng^=rng>>17;rng^=rng<<5;return rng;
}
static const char *const names[]={"PI","E","iTex","pTex","tex","mv","fCode","iCount","mcVar",
    "var","isI","isP","isB","avgQP","qComp","avgIITex","avgPITex","avgPPTex","avgBPTex","avgTex",NULL};
typedef double (*Func)(void *,double);

int main(void)
{
    static const char *const expressions[]={
        "PI+E+iTex+pTex+tex+mv+fCode+iCount+mcVar+var+isI+isP+isB+avgQP+qComp+avgIITex+avgPITex+avgPPTex+avgBPTex+avgTex",
        "bits2qp(qp2bits(tex))","qp2bits(-1)+bits2qp(0.5)","0/0","-1","1/0","sqrt(tex)+mv",
        "tex^qComp","avgTex","0","avgQP+isI+isP+isB","st(0,ld(0)+1);ld(0)"};
    enum {N=sizeof(expressions)/sizeof(*expressions)};
    static AVExpr *trees[2][N];
    const char *fnames[]={"bits2qp","qp2bits",NULL};
    Func funcs[2][3]={{original_bits2qp_cb,original_qp2bits_cb,NULL},{bits2qp_cb,qp2bits_cb,NULL}};
    for(int k=0;k<2;k++)for(int e=0;e<N;e++)
        if(av_expr_parse(&trees[k][e],expressions[e],names,fnames,funcs[k],NULL,NULL,0,NULL)<0)return 2;
    av_log_set_level(AV_LOG_ERROR);av_log_set_callback(log_message);
    encoder.s.c.avctx=&codec;codec.rc_override=overrides;
    unsigned nan_errors=0, with_logs=0, overlap=0;
    for(trial=0;trial<18432;trial++){
        int e=trial%N,frame=trial%9-4;
        entry.pict_type=1+trial/3%3;entry.new_pict_type=1+trial/7%3;
        entry.i_tex_bits=(int)(sample()&0x1ffffff)-111;entry.p_tex_bits=(int)(sample()&0x1ffffff)-111;
        entry.f_code=(int)(sample()%16)-2;entry.b_code=(int)(sample()%16)-2;
        entry.mv_bits=sample()&0x1fff;entry.i_count=(int)(sample()%481)-3;
        entry.mc_mb_var_sum=(int64_t)((uint64_t)sample()<<32|sample());
        entry.mb_var_sum=(int64_t)((uint64_t)sample()<<32|sample());
        entry.qscale=(float)((int)(sample()&0x1ffffff)-333)/97.0f;
        if(trial%67==0)entry.qscale=av_int2float(0x7fc03421);
        if(trial%71==0)entry.qscale=-0.0f;
        encoder.s.c.mb_num=trial%37?1178:0;
        codec.qcompress=(float)((int)(sample()%300)-100)/93.0f;
        codec.i_quant_factor=(float)((int)(sample()%140)-89)/37.0f;
        codec.b_quant_factor=(float)((int)(sample()%140)-89)/37.0f;
        codec.i_quant_offset=(float)((int)(sample()&0xffffff)-300)/311.0f;
        codec.b_quant_offset=(float)((int)(sample()&0xffffff)-300)/317.0f;
        for(int t=1;t<=3;t++){
            RateControlContext *h=&encoder.rc_context;
            h->frame_count[t]=trial%43?1+(int)(sample()%5000):0;
            h->i_cplx_sum[t]=(uint64_t)sample()<<32|sample();
            h->p_cplx_sum[t]=(uint64_t)sample()<<32|sample();
            h->qscale_sum[t]=(uint64_t)sample()<<32|sample();
        }
        codec.rc_override_count=trial%7-2;
        overrides[0]=(RcOverride){-2,3,0,0.375f};
        overrides[1]=(RcOverride){-1,1,trial%5-1,1.25f};
        overrides[2]=(RcOverride){0,2,0,-2.0f};
        overrides[3]=(RcOverride){1,1,3,100.0f};
        overlap+=codec.rc_override_count>=3&&frame>=0&&frame<=1;
        encoder.rc_context.rc_eq=(char*)expressions[e];
        double start=trial%89==0?av_int2double(UINT64_C(0x7ff8000087654321)):(double)((int)sample())/109.0;
        double rate=(double)((int)(sample()%2000)-397)/101.0;
        if(trial%109==0)rate=av_int2double(UINT64_C(0x7ff8000012345678));
        if(trial%127==0)rate=-0.0;
        uint64_t result[2],total[2];char expected[sizeof(messages)];
        for(impl=0;impl<2;impl++){
            encoder.rc_context.pass1_rc_eq_output_sum=start;encoder.rc_context.rc_eq_eval=trees[impl][e];
            used=0;messages[0]=0;evals=0;
            double v=impl?get_qscale(&encoder,&entry,rate,frame):original_get_qscale(&encoder,&entry,rate,frame);
            if(evals!=1)abort();
            result[impl]=av_double2int(v);total[impl]=av_double2int(encoder.rc_context.pass1_rc_eq_output_sum);
            if(!impl)memcpy(expected,messages,used+1);
        }
        if(result[0]!=result[1]||total[0]!=total[1]||strcmp(expected,messages)){
            fprintf(stderr,"case %d expression %s frame %d result %016"PRIx64"/%016"PRIx64
                    " sum %016"PRIx64"/%016"PRIx64" logs [%s][%s]\n",trial,expressions[e],
                    frame,result[0],result[1],total[0],total[1],expected,messages);return 1;
        }
        nan_errors+=strstr(messages,"Error evaluating rc_eq")!=NULL;with_logs+=used!=0;
    }
    uint64_t den[]={0,UINT64_C(0x8000000000000000),UINT64_C(0x3feccccccccccccd),
        UINT64_C(0x3feccccccccccccc),UINT64_C(0x3fecccccccccccce),UINT64_C(0x8000000000000001),
        UINT64_C(0xfff0000000000000),UINT64_C(0x7ff0000000000000),UINT64_C(0x7ff8327912346789),
        UINT64_C(0xfff8327912345678),UINT64_C(0xbff0000000000000)};
    unsigned ratios=0;
    for(int inv=0;inv<2;inv++)for(size_t i=0;i<sizeof(den)/sizeof(*den);i++){
        uint64_t v[2];char expected[sizeof(messages)];
        for(int k=0;k<2;k++){used=0;messages[0]=0;v[k]=av_double2int(funcs[k][inv?0:1](&entry,av_int2double(den[i])));
            if(!k)strcpy(expected,messages);}
        if(v[0]!=v[1]||strcmp(expected,messages))return 1;
        ratios++;
    }
    for(int k=0;k<2;k++)for(int e=0;e<N;e++)av_expr_free(trees[k][e]);
    printf("%d equations matched all 21 constants, return, sum mutation and logs; %u NaN errors, %u diagnostic cases, %u overlapping override cases, %u ratio boundaries\n",trial,nan_errors,with_logs,overlap,ratios);
}
