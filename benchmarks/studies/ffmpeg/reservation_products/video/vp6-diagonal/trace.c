/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Observer for the actual function installed by the source-specific CPU dispatcher. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"

typedef void (*diagonal_call)(uint8_t *, const uint8_t *, ptrdiff_t, const int16_t *, const int16_t *);
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
void ff_vp6_filter_diag4_sse2(uint8_t *dst, const uint8_t *src, ptrdiff_t stride,
                              const int16_t *h, const int16_t *v);
#endif
static diagonal_call actual_diagonal;
static int implementation;
struct __attribute__((packed)) diagonal_trace {
    int32_t implementation, stride, intersects;
    int16_t h[4], v[4];
    uint8_t source[11][11], dst[8][8];
};

static void observe_diagonal(uint8_t *dst, const uint8_t *src, ptrdiff_t stride,
                             const int16_t *h, const int16_t *v)
{
    struct diagonal_trace trace = {.implementation=implementation, .stride=stride};
    memcpy(trace.h,h,sizeof(trace.h));memcpy(trace.v,v,sizeof(trace.v));
    for (int y=-1; y<=9; y++) {
        const uint8_t *row=src+y*stride-1;
        memcpy(trace.source[y+1],row,11);
        for(int r=0;r<8;r++) {
            uintptr_t a=(uintptr_t)row,b=(uintptr_t)(dst+r*stride);
            trace.intersects |= a<b+8 && b<a+11;
        }
    }
    actual_diagonal(dst,src,stride,h,v);
    for(int y=0;y<8;y++)memcpy(trace.dst[y],dst+y*stride,8);
    static FILE *log;
    if (!log) log=fopen(getenv("VP6_DIAG_TRACE"),"ab");
    if(!log || fwrite(&trace,sizeof(trace),1,log)!=1)abort();
}

static void observe_dispatch(VP6DSPContext *s)
{
    actual_diagonal=s->vp6_filter_diag4;
    implementation=actual_diagonal==vp6_filter_diag4_c ? 0 : 2;
#if ARCH_X86 && HAVE_SSE2_EXTERNAL
    if(actual_diagonal==ff_vp6_filter_diag4_sse2)implementation=1;
#endif
    fprintf(stderr,"DIAG_DISPATCH implementation=%d flags=%d\n",implementation,av_get_cpu_flags());
    if(getenv("VP6_DIAG_TRACE"))s->vp6_filter_diag4=observe_diagonal;
}
