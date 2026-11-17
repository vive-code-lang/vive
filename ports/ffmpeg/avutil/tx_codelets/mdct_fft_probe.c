/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"
#include <stdio.h>
#include <string.h>

extern const FFTXCodelet *const ff_tx_codelet_list_float_c[];
extern const FFTXCodelet *const ff_tx_codelet_list_double_c[];
extern const FFTXCodelet *const ff_tx_codelet_list_int32_c[];

static const FFTXCodelet *standard(int precision, int inverse)
{
    const FFTXCodelet *const *lists[] = {ff_tx_codelet_list_float_c, ff_tx_codelet_list_double_c, ff_tx_codelet_list_int32_c};
    const enum AVTXType types[] = {AV_TX_FLOAT_MDCT, AV_TX_DOUBLE_MDCT, AV_TX_INT32_MDCT};
    uint64_t direction = inverse ? FF_TX_INVERSE_ONLY : FF_TX_FORWARD_ONLY;
    for (const FFTXCodelet *const *entry = lists[precision]; *entry; ++entry)
        if ((*entry)->type == types[precision] && ((*entry)->flags & direction) &&
            (*entry)->prio == FF_TX_PRIO_BASE && (*entry)->factors[0] == 2)
            return *entry;
    abort();
}

typedef struct Buffer { uint8_t *raw, *origin; size_t size; } Buffer;

static Buffer buffer(int cells, ptrdiff_t step, size_t width)
{
    ptrdiff_t last = (cells-1)*step;
    const size_t align = av_cpu_max_align(), span = (size_t)(FFMAX(last,0)-FFMIN(last,0))+width;
    Buffer b = {.size = span + 3*align};
    b.raw = av_malloc(b.size);
    if (!b.raw) abort();
    uintptr_t logical = (uintptr_t)(b.raw + align) - FFMIN(last,0);
    b.origin = (uint8_t *)((logical + align-1)/align*align);
    memset(b.raw, 0xa5, b.size);
    return b;
}

static void observe(int precision, int n, int inverse, int step, int aligned, int scale_id, int regime, int proof)
{
    const int types[] = {AV_TX_FLOAT_MDCT, AV_TX_DOUBLE_MDCT, AV_TX_INT32_MDCT};
    const FFTXCodelet *cd = standard(precision,inverse);
    const size_t width = precision==1 ? 8 : 4;
    const double scales[] = {1.0, 0.375, -1.25};
    const double scale_d = scales[scale_id];
    const float scale_f = scale_d;
    const void *scale = precision==1 ? (const void *)&scale_d : (const void *)&scale_f;
    const uint64_t flags = FF_TX_OUT_OF_PLACE | (aligned ? FF_TX_ALIGNED : AV_TX_UNALIGNED);
    AVTXContext *s = av_mallocz(sizeof(*s));
    s->len=n; s->inv=inverse; s->type=types[precision]; s->flags=flags|cd->flags; s->cd_self=cd;
    int status = cd->init(s,cd,flags,NULL,n,inverse,scale);
    int head[] = {status, status<0 ? 0 : !!(s->sub[0].flags & FF_TX_PRESHUFFLE)};
    fwrite(head,sizeof(head),1,stdout);
    if (status<0) { av_tx_uninit(&s); return; }
    int source_cells = inverse ? n : 2*n;
    ptrdiff_t input_step = inverse ? step : (ptrdiff_t)width;
    ptrdiff_t output_step = inverse ? (ptrdiff_t)width : step;
    Buffer in = buffer(source_cells,input_step,width), out = buffer(n,output_step,width);
    uint32_t seed=2517+n+regime;
    for (int i=0;i<source_cells;i++) {
        seed=1664525u*seed+1013904223u;
        uint8_t *p=in.origin+(ptrdiff_t)i*input_step;
        if (precision==0) { float x=(float)((double)(int32_t)seed/(regime?0x1p25:0x1p15)); memcpy(p,&x,4); }
        else if (precision==1) { double x=(double)(int32_t)seed/(regime?0x1p25:0x1p15); memcpy(p,&x,8); }
        else { int32_t x=regime?(int32_t)seed>>9:(int32_t)seed; memcpy(p,&x,4); }
    }
    for (int i=0;i<n;i++) {
        uint8_t *p=out.origin+(ptrdiff_t)i*output_step;
        for (size_t j=0;j<width;j++)p[j]=31*i+13*j+17;
    }
    cd->function(s,out.origin,in.origin,step);
    if (proof) {
        ptrdiff_t first=FFMIN(0,(n-1)*output_step);
        size_t off=(size_t)((out.origin+first)-out.raw), distance=output_step<0?-output_step:output_step;
        for (size_t i=0;i<out.size;i++) {
            int active = i>=off && i-off<=(n-1)*distance+width-1 && ((i-off)%distance)<width;
            if (!active && out.raw[i]!=0xa5) exit(4);
        }
    }
    for (int i=0;i<n;i++)fwrite(out.origin+(ptrdiff_t)i*output_step,width,1,stdout);
    av_free(in.raw); av_free(out.raw); av_tx_uninit(&s);
}

int main(int argc,char **argv)
{
    if (argc!=3) return 2;
    if (!atoi(argv[1])) av_force_cpu_flags(0);
    int p,n,inv,step,align,scale,regime;
    while(scanf("%d%d%d%d%d%d%d",&p,&n,&inv,&step,&align,&scale,&regime)==7) {
        observe(p,n,inv,step,align,scale,regime,atoi(argv[2]));
        fflush(stdout);
    }
    return ferror(stdout)!=0;
}
