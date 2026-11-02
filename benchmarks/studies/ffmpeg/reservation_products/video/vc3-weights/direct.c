/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/dnxhddec.c"
#include <string.h>
#include <time.h>
#define PUBLIC __attribute__((visibility("default")))
PUBLIC int td_weights(int cid, uint8_t *weights) {
    const CIDEntry *c=ff_dnxhd_get_cid_table(cid);
    if (!c || !c->luma_weight || !c->chroma_weight) return 0;
    memcpy(weights,c->luma_weight,64);memcpy(weights+64,c->chroma_weight,64);
    return 1;
}
static __attribute__((noinline)) int td_clang(const DNXHDContext *ctx, RowContext *row, int qscale) {
    int i;
        for (i = 0; i < 64; i++) {
            row->luma_scale[i]   = qscale * ctx->cid_table->luma_weight[i];
            row->chroma_scale[i] = qscale * ctx->cid_table->chroma_weight[i];
        }
    return 0;
}
static __attribute__((noinline)) int td_vive(const DNXHDContext *ctx, RowContext *row, int qscale) {
    int i;
#if CONFIG_LIBVIVE_DNXHD
        if (!vive_dnxhd_scale_weights(ctx->cid_table->luma_weight, 64,
                                      (uint8_t *)row->luma_scale, sizeof(row->luma_scale),
                                      qscale, HAVE_BIGENDIAN) ||
            !vive_dnxhd_scale_weights(ctx->cid_table->chroma_weight, 64,
                                      (uint8_t *)row->chroma_scale, sizeof(row->chroma_scale),
                                      qscale, HAVE_BIGENDIAN))
            return AVERROR_INVALIDDATA;
#else
        for (i = 0; i < 64; i++) {
            row->luma_scale[i]   = qscale * ctx->cid_table->luma_weight[i];
            row->chroma_scale[i] = qscale * ctx->cid_table->chroma_weight[i];
        }
#endif
    return 0;
}
PUBLIC void td_expected(int cid, int qscale, int *result) {
    DNXHDContext ctx={.cid_table=ff_dnxhd_get_cid_table(cid)};
    RowContext row;
    td_clang(&ctx,&row,qscale);
    memcpy(result,row.luma_scale,sizeof(row.luma_scale));
    memcpy(result+64,row.chroma_scale,sizeof(row.chroma_scale));
}
PUBLIC uint64_t td_clock(int selected,int cid,int holds,int iterations,uint64_t *receipt) {
    DNXHDContext ctx={.cid_table=ff_dnxhd_get_cid_table(cid)};
    RowContext row={.last_qscale=-1};
    int (*update)(const DNXHDContext *,RowContext *,int)=selected?td_vive:td_clang;
    unsigned word=129137;
    int q=0;uint64_t sum=0,changes=0;
    struct timespec a,b;clock_gettime(CLOCK_MONOTONIC_RAW,&a);
    for (int i=0;i<iterations;i++) {
        word=word*1664525u+1013904223u;
        if (!holds || !(i%8)) q=word>>21;
        if (q!=row.last_qscale) {
            if (update(&ctx,&row,q)<0) return 0;
            row.last_qscale=q;changes++;
        }
        sum+=row.luma_scale[(word>>12)&63]+row.chroma_scale[(word>>6)&63];
    }
    clock_gettime(CLOCK_MONOTONIC_RAW,&b);
    receipt[0]=sum; receipt[1]=changes;
    return ((uint64_t)b.tv_sec-a.tv_sec)*1000000000+b.tv_nsec-a.tv_nsec;
}
