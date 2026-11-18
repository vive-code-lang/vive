/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <errno.h>
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <xmmintrin.h>
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

TX_DECL_FN(mdct_inv, avx2)
bool vive_tx_fft_mdct_fused_pre(const uint8_t *, size_t, const uint8_t *, size_t,
                                const uint8_t *, size_t, uint8_t *, size_t,
                                uint64_t, uint64_t, uint64_t, uint64_t);
bool vive_tx_fft_mdct_fused_post(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t);

/* The stock AVX2 entry calls a private-register FFT with its output in RSI.
 * Snapshot the actual pre-rotation and substitute chosen FFT bins. This lets
 * the test observe both original stages independently, including MXCSR. */
static uint32_t captured[128] __attribute__((used));
static uint32_t bins[128] __attribute__((used));
static unsigned count __attribute__((used));
static unsigned pre_mxcsr __attribute__((used)), clean_mxcsr __attribute__((used));
__attribute__((naked)) static void observe_fft(AVTXContext *s, void *out, void *in, ptrdiff_t stride)
{
    __asm__("push %rdi\n push %rsi\n push %rcx\n push %rax\n"
            "mov %rsi,%rax\n lea captured(%rip),%rdi\n mov count(%rip),%ecx\n rep movsl\n"
            "mov %rax,%rdi\n lea bins(%rip),%rsi\n mov count(%rip),%ecx\n rep movsl\n"
            "stmxcsr pre_mxcsr(%rip)\n ldmxcsr clean_mxcsr(%rip)\n"
            "pop %rax\n pop %rcx\n pop %rsi\n pop %rdi\n ret\n");
}

static const uint32_t edges[] = {
    0,0x80000000,1,0x80000001,0x007fffff,0x807fffff,0x00800000,0x80800000,
    0x3f800001,0xbf000001,0x7f7fffff,0xff7fffff,0x7f800000,0xff800000,
    0x7fc00015,0xffc0f00d,0x7f80002a,0xff8000f1,
};
static uint32_t word(uint32_t *state, unsigned i, unsigned regime)
{
    *state = *state * 1664525u + 1013904223u;
    if (regime == 0) return (*state & 0x807fffff) | ((110 + *state % 29) << 23);
    if (regime == 1) return edges[i % FF_ARRAY_ELEMS(edges)];
    return *state;
}

static unsigned bad[2], calls[2];
static void compare(unsigned stage, const uint32_t *a, const uint32_t *b, int n,
                    unsigned want, unsigned have, int step, int mode, int denorm, int regime, int gain)
{
    int i=0;
    while (i<n && a[i]==b[i]) ++i;
    ++calls[stage];
    if (i==n && ((want^have)&0x3f)==0) return;
    if (++bad[stage] <= 6)
        fprintf(stderr,"%s n %d step %d mode %d denorm %d input %d gain %d slot %d %08x/%08x MXCSR %x/%x\n",
                stage ? "post" : "pre",n,step,mode,denorm,regime,gain,i,i<n?a[i]:0,i<n?b[i]:0,want&63,have&63);
}

int main(void)
{
    const int lengths[]={16,32,96,128}, steps[]={4,8,12,3,5,7,-4,-3,-7,-8,0};
    const int modes[]={FE_TONEAREST,FE_DOWNWARD,FE_UPWARD,FE_TOWARDZERO};
    const uint64_t gains[]={UINT64_C(0x3ff0000000000000),UINT64_C(0xbfe8000000000000),
        UINT64_C(0x0000000000000001),UINT64_C(0x7ff0000000000000),UINT64_C(0x7ff800adc0000000)};
    uint8_t input[1600];
    uint32_t stock[128], result[128];
    _Alignas(32) int map[128];
    unsigned saved=_mm_getcsr();
    for(unsigned l=0;l<FF_ARRAY_ELEMS(lengths);l++) for(unsigned g=0;g<FF_ARRAY_ELEMS(gains);g++){
        int n=lengths[l],half=n/2;
        AVTXContext child={.len=half}, parent={.len=n,.sub=&child,.map=map,.fn={observe_fft}};
        for(int i=0;i<half;i++) {map[i]=(i*5+7)%half; map[half+map[i]]=i;}
        memcpy(&parent.scale_d,&gains[g],8);
        fesetround(FE_TONEAREST);
        _mm_setcsr(_mm_getcsr() & ~0x8040u);
        if(ff_tx_mdct_gen_exp_float(&parent,map)) return 2;
        size_t bytes=n*sizeof(float);
        count=n;
        for(unsigned p=0;p<FF_ARRAY_ELEMS(steps);p++) for(unsigned reg=0;reg<3;reg++){
            int step=steps[p], first=step<0 ? -(n-1)*step : 0;
            size_t extent=(n-1)*abs(step)+4;
            uint32_t random=0x754931b1u + n;
            memset(input,0xa6,sizeof(input));
            for(int i=0;i<n;i++) {uint32_t sample=word(&random,i,reg);
                memcpy(input+1+first+i*step,&sample,4);
                bins[i]=word(&random,i*5+3,reg);
            }
            for(int m=0;m<4;m++) for(int dz=0;dz<4;dz++) {
                fesetround(modes[m]);
                clean_mxcsr=(_mm_getcsr()&~0x807fu) | (dz&1 ? 0x40u:0) | (dz&2 ? 0x8000u:0);
                _mm_setcsr(clean_mxcsr);
                ff_tx_mdct_inv_float_avx2(&parent,stock,input+1+first,step);
                unsigned post=_mm_getcsr();
                _mm_setcsr(clean_mxcsr);
                if(!vive_tx_fft_mdct_fused_pre(input+1,extent,(const uint8_t *)map,bytes,
                    (const uint8_t *)parent.exp,bytes*2,(uint8_t *)result,bytes,n,first,step,0)) return 3;
                unsigned pre=_mm_getcsr();
                compare(0,captured,result,n,pre_mxcsr,pre,step,m,dz,reg,g);
                memcpy(result,bins,bytes);
                _mm_setcsr(clean_mxcsr);
                if(!vive_tx_fft_mdct_fused_post((const uint8_t *)parent.exp,bytes*2,(uint8_t *)result,bytes,n,0)) return 3;
                unsigned actual=_mm_getcsr();
                compare(1,stock,result,n,post,actual,step,m,dz,reg,g);
            }
        }
        av_freep(&parent.exp);
    }
    _mm_setcsr(saved);
    printf("pre %u cases, %u differences\npost %u cases, %u differences\n",calls[0],bad[0],calls[1],bad[1]);
    return !!(bad[0] || bad[1]);
}
