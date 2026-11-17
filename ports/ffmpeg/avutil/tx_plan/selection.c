/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/cpu.h"
#include "libavutil/mem.h"
#include "libavutil/tx_priv.h"

static void record(const void *v, size_t size)
{
    if (fwrite(v,1,size,stdout) != size) exit(2);
}

static void plan(const AVTXContext *node)
{
    const char *name = node->cd_self->name;
    uint32_t size = name ? strlen(name) : 0;
    int shape[] = {node->len,node->inv,node->type,node->nb_sub,node->map_dir};
    record(shape,sizeof(shape)); record(&node->flags,sizeof(node->flags)); record(&size,sizeof(size));
    if (size) record(name,size);
    for (int j=0;j<node->nb_sub;j++) plan(node->sub+j);
}

/* The callback can still inspect its own allocations, after its descendants
   have been released. Exercise both clear-for-reuse and full destruction. */
static int observed_uninit(AVTXContext *node)
{
    uint32_t state[] = { (uint32_t)(uintptr_t)node->opaque, !!node->map, !!node->exp,
                          !!node->tmp, node->nb_sub, !!node->sub,
                          node->sub ? !!node->sub[0].map : 0 };
    record(state,sizeof(state));
    return 0;
}

static const FFTXCodelet observed = { .uninit = observed_uninit };

static void lifecycle(void)
{
    for (int release=0; release<2; release++) {
        AVTXContext *top=av_mallocz(sizeof(*top));
        top->sub=av_calloc(TX_MAX_SUB,sizeof(*top));top->nb_sub=2;
        top->sub[0].sub=av_calloc(TX_MAX_SUB,sizeof(*top));top->sub[0].nb_sub=1;
        AVTXContext *nodes[]={top,&top->sub[0],&top->sub[1],&top->sub[0].sub[0]};
        for(unsigned i=0;i<4;i++) {
            nodes[i]->cd_self=&observed;nodes[i]->opaque=(void*)(uintptr_t)(i+1);
            nodes[i]->map=av_malloc(16);nodes[i]->exp=av_malloc(16);nodes[i]->tmp=av_malloc(16);
        }
        if(release) av_tx_uninit(&top);
        else {
            AVTXContext *allocated=top->sub;
            ff_tx_clear_ctx(top);
            if(top->sub!=allocated || top->sub[0].sub || top->map || top->nb_sub) exit(5);
            av_freep(&top->sub);av_freep(&top);
        }
        if(top) exit(6);
    }
    for(int type=0;type<AV_TX_NB;type++) {
        AVTXContext *ctx=NULL;av_tx_fn fn=NULL;
        int ret=av_tx_init(&ctx,&fn,type,0,1,NULL,0);
        record(&ret,sizeof(ret));
        if(ret<0)continue;
        uint8_t src[32],dst[32];memset(src,0xb4,sizeof(src));memset(dst,0x33,sizeof(dst));
        fn(ctx,dst,src,8);record(dst,sizeof(dst));
        fn(ctx,dst,dst,8);record(dst,sizeof(dst));av_tx_uninit(&ctx);
    }
}

/* FFmpeg's allocator can refuse an individual child or its auxiliary map.
   Report the public result and successful plan, then free the graph normally. */
static void allocation_failures(void)
{
    const size_t limits[] = {1, 16, 32, 64, 128, 256, 512, 768, 1024, 4096, 8192, 32768};
    const int types[] = {AV_TX_FLOAT_FFT, AV_TX_DOUBLE_MDCT, AV_TX_INT32_RDFT, AV_TX_FLOAT_DCT_I};
    const int sizes[] = {8, 30, 60, 128, 210, 480};
    for (unsigned i = 0; i < sizeof(limits)/sizeof(*limits); i++)
        for (unsigned t = 0; t < sizeof(types)/sizeof(*types); t++)
            for (unsigned n = 0; n < sizeof(sizes)/sizeof(*sizes); n++) {
                av_max_alloc(limits[i]);
                AVTXContext *ctx = NULL;
                av_tx_fn fn = NULL;
                int code = av_tx_init(&ctx, &fn, types[t], n & 1, sizes[n], NULL, 0);
                record(&code, sizeof(code));
                if (code >= 0) plan(ctx);
                av_tx_uninit(&ctx);
                av_max_alloc(SIZE_MAX);
            }
}

int main(void)
{
    lifecycle();
    allocation_failures();
    const int lengths[] = {2,3,4,5,6,7,8,9,12,15,16,20,25,27,30,32,45,60,63,64,75,
                          96,105,112,120,128,180,210,225,240,251,256,480,512,720,
                          960,1024,1920,2048,3840,4096,15360,32768};
    for (int mode=0;mode<2;mode++) {
        av_force_cpu_flags(mode ? -1 : 0);
        for (int type=0; type<AV_TX_NB; type++)
            for (int inv=0;inv<2;inv++) {
                for (unsigned z=0;z<sizeof(lengths)/sizeof(*lengths);z++) {
                    int n=lengths[z], parts[TX_MAX_DECOMPOSITIONS];
                    int k=ff_tx_decompose_length(parts,type,n,inv);
                    record(&k,sizeof(k)); if(k>0) record(parts,k*sizeof(*parts));
                    if (n>512) continue;
                    if ((type==AV_TX_FLOAT_MDCT||type==AV_TX_DOUBLE_MDCT||type==AV_TX_INT32_MDCT) && (n&1)) continue;
                    for (unsigned flags=0;flags<4;flags++) {
                        AVTXContext *ctx=NULL;av_tx_fn fn=NULL;
                        int status=av_tx_init(&ctx,&fn,type,inv,n,NULL,flags);
                        record(&status,sizeof(status));
                        if (status<0) continue;
                        plan(ctx); av_tx_uninit(&ctx);
                    }
                }
            }
    }
    return 0;
}
