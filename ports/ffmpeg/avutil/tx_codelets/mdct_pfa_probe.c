/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

static void emit(const void *v,size_t bytes)
{
    if (fwrite(v,1,bytes,stdout)!=bytes) exit(2);
}

/* Non-dyadic significands and occasional subnormals distinguish alternate
   arithmetic groupings under directed rounding. */
static void fill_samples(uint8_t *in, size_t count, int kind, unsigned n, int inv, int varied)
{
    uint64_t state = UINT64_C(0x674d86ac3b9fe255) ^ n ^ (kind << 15) ^ inv;
    for (size_t i = 0; i < count; i++) {
        if (!varied) {
            int32_t sample = (int)((i*i*13+i*11+n)%293)-147;
            if (kind == 0) ((float *)in)[i] = sample / 256.0f;
            else if (kind == 1) ((double *)in)[i] = sample / 256.0;
            else ((int32_t *)in)[i] = sample * 1048576;
            continue;
        }
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        if (kind == 0) {
            uint32_t bits = state & UINT32_C(0x807fffff);
            if (i % 17 != 16) bits |= (uint32_t)(119 + (state >> 53) % 18) << 23;
            memcpy(in + 4*i, &bits, 4);
        } else if (kind == 1) {
            uint64_t bits = state & UINT64_C(0x800fffffffffffff);
            if (i % 17 != 16) bits |= (UINT64_C(1015) + (state >> 55) % 18) << 52;
            memcpy(in + 8*i, &bits, 8);
        } else {
            ((int32_t *)in)[i] = (int32_t)state;
        }
    }
}

/* The public MDCT stride is a byte distance. Compare packed and scattered
   views of the same logical samples, including every unwritten output byte. */
static void check_byte_stride(AVTXContext *ctx, av_tx_fn fn, unsigned n, unsigned width,
                              int inv, const uint8_t *source)
{
    for (int sign = -1; sign <= 1; sign += 2) {
        ptrdiff_t step = sign * (ptrdiff_t)(width + 1);
        size_t anchor = sign < 0 ? (n - 1) * (width + 1) : 0;
        size_t span = (n - 1) * (width + 1) + width + 9;
        uint8_t *strided = av_malloc(span), *expected = av_malloc(span);
        uint8_t *flat = av_malloc(2 * n * width), *work = av_malloc(2 * n * width);
        uint8_t *result = av_malloc(2 * n * width);
        if (!strided || !expected || !flat || !work || !result) exit(3);
        memset(strided,0x5a,span);memset(expected,0x5a,span);
        memset(flat,0x5a,2*n*width);memset(result,0x5a,2*n*width);
        memcpy(work,source,2*n*width);
        if(inv) for(unsigned i=0;i<n;i++)
            memcpy(strided+anchor+i*step,source+i*width,width);
        feclearexcept(FE_ALL_EXCEPT);fn(ctx,flat,work,width);
        int exceptions=fetestexcept(FE_ALL_EXCEPT);
        memcpy(work,source,2*n*width);
        feclearexcept(FE_ALL_EXCEPT);
        if(inv) fn(ctx,result,strided+anchor,step);
        else fn(ctx,strided+anchor,work,step);
        if(fetestexcept(FE_ALL_EXCEPT)!=exceptions)exit(6);
        if(inv) {
            if(memcmp(result,flat,2*n*width))exit(7);
        } else {
            for(unsigned i=0;i<n;i++) memcpy(expected+anchor+i*step,flat+i*width,width);
            if(memcmp(strided,expected,span))exit(8);
        }
        av_free(strided);av_free(expected);av_free(flat);av_free(work);av_free(result);
    }
}

int main(int argc, char **argv)
{
    const unsigned sizes[]={6,10,12,14,18,20,24,28,30,36,40,42,48,54,56,60,66,70,72,
                            84,90,96,105*2,112,120,126,144,150,168,180,196,216,224,
                            240,252,280,300,336,360,378,420,450,480,504,540,560,630,720,840,882,960,1260};
    unsigned count[3][2][16]={0},total=0,negative=0;
    const unsigned radices[]={3,5,7,9,15};
    av_force_cpu_flags(0);
    for(int kind=0;kind<3;kind++)for(int inv=0;inv<2;inv++)
      for(unsigned j=0;j<sizeof(sizes)/sizeof(*sizes);j++)for(unsigned gain=0;gain<2;gain++){
        unsigned n=sizes[j],width=kind==1?8:4;
        /* Choose tables under the same environment; vary the active mode for execution. */
        fesetround(FE_TONEAREST);
        float sf=gain?-0.625f:0.75f;double sd=gain?-0.625:0.75;
        AVTXContext *ctx=NULL;av_tx_fn fn=NULL;
        int s=av_tx_init(&ctx,&fn,AV_TX_FLOAT_MDCT+kind*2,inv,n,kind==1?(void*)&sd:(void*)&sf,AV_TX_UNALIGNED);
        if(s<0)continue;
        unsigned radix=0;const char *name=ctx->cd_self->name;
        if(!name || sscanf(name,"mdct_pfa_%uxM_",&radix)!=1 || !radix || radix>15){ av_tx_uninit(&ctx);continue;}
        count[kind][inv][radix]++;
        const int modes[] = {FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
        for(unsigned rounding=0;rounding<4;rounding++) {
          if(fesetround(modes[rounding]))exit(9);
          for(int step=-2;step<=3;step++){
          if(!step)continue;
          unsigned extra=17,span=(2*n*3+extra)*width;
          uint8_t *in=av_malloc(span),*out=av_malloc(span);
          if(!in||!out)exit(3);
          fill_samples(in, span / width, kind, n, inv, gain);
          if (argc == 2 && !strcmp(argv[1], "byte-stride") && step == 1)
              check_byte_stride(ctx,fn,n,width,inv,in);
          memset(out,0x5a,span);
          size_t anchor=step<0?(n-1)*(unsigned)-step*width:0;
          int head[]={kind,inv,n,step,gain,radix,rounding};
          emit(head,sizeof(head));
          feclearexcept(FE_ALL_EXCEPT);
          fn(ctx,out+(!inv?anchor:0),in+(inv?anchor:0),(ptrdiff_t)step*width);
          int flags=fetestexcept(FE_ALL_EXCEPT);
          emit(&flags,sizeof(flags));emit(out,span);emit(in,span);
          total++;negative+=step<0;
          av_free(in);av_free(out);
          }
        }
        av_tx_uninit(&ctx);
      }
    for(int k=0;k<3;k++)for(int inv=0;inv<2;inv++)for(unsigned i=0;i<5;i++)
      if(!count[k][inv][radices[i]])return 4;
    fprintf(stderr,"%u transforms, %u negative strides, four rounding modes, all 30 scalar/radix/direction combinations\n",total,negative);
    return 0;
}
