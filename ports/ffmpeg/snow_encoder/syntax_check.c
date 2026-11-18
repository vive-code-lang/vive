/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "config.h"
#include "libavutil/internal.h"
#define put_symbol stock_symbol
#define put_symbol2 stock_run
#define encode_header stock_header
#define update_last_header_values stock_remember
#include "libavcodec/snowenc.c"
#undef put_symbol
#undef put_symbol2
#undef encode_header
#undef update_last_header_values
#include "snow_encoder.h"
#include "entropy_adapter.h"
#include "header_adapter.h"

static uint32_t seed = 0xe5ab4851;
static uint32_t number(void) { seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5; }
static uint8_t output[2][8192];
static SnowContext ctx[2];
static int equal_coder(int trial)
{
    RangeCoder *a = &ctx[0].c, *b = &ctx[1].c;
    if (a->low != b->low || a->range != b->range || a->outstanding_count != b->outstanding_count ||
        a->outstanding_byte != b->outstanding_byte || a->bytestream-output[0] != b->bytestream-output[1] ||
        memcmp(output[0],output[1],sizeof(output[0]))) {
        fprintf(stderr,"Snow writer differs on trial %d\n",trial); return 0;
    }
    return 1;
}
int main(void)
{
    for (int t=0;t<512;t++) {
        uint8_t states[2][32];
        memset(output,0xcc,sizeof(output)); memset(ctx,0,sizeof(ctx));
        for (int i=0;i<32;i++) states[0][i]=states[1][i]=8+number()%241;
        for (int i=0;i<2;i++) { ff_init_range_encoder(&ctx[i].c,output[i],sizeof(output[i])); ff_build_rac_states(&ctx[i].c,(1LL<<32)/20,248); }
        for (int i=0;i<96;i++) {
            int kind=number()&1, arg=kind?(int)(number()%14)-4:number()&1;
            int v=(number()&0xffffff)>>(number()%24);
            if (!kind && arg && (number()&1)) v=-v;
            (kind?stock_run:stock_symbol)(&ctx[0].c,states[0],v,arg);
            (kind?put_symbol2:put_symbol)(&ctx[1].c,states[1],v,arg);
            if (!equal_coder(t) || memcmp(states[0],states[1],32)) return 1;
        }
        SnowContext *a=&ctx[0], *b=&ctx[1];
        a->keyframe=t&1; a->always_reset=!!(t&2); a->nb_planes=t%3?3:1; a->max_ref_frames=1+number()%8;
        a->spatial_decomposition_count=1+number()%5; a->last_spatial_decomposition_count=1+number()%5;
        a->spatial_decomposition_type=number()&1; a->qlog=(int)(number()%201)-128;
        a->qbias=number()%5; a->mv_scale=number()%8; a->block_max_depth=number()&1;
        a->colorspace_type=a->nb_planes==1; a->chroma_h_shift=a->chroma_v_shift=number()%3;
        a->last_qlog=(int)(number()%201)-128; a->last_qbias=number()%5; a->last_mv_scale=number()%8;
        for (int p=0;p<2;p++) {
            Plane *pl=&a->plane[p]; pl->htaps=2*(1+number()%3); pl->diag_mc=number()&1;
            for (int n=0;n<4;n++) pl->hcoeff[n]=(int)(number()%61)-30;
            for (int l=0;l<a->spatial_decomposition_count;l++) for (int o=0;o<4;o++) pl->band[l][o].qlog=(int)(number()%47)-16;
        }
        ff_snow_reset_contexts(a); RangeCoder saved=b->c; *b=*a; b->c=saved;
        stock_header(a); encode_header(b); if (!equal_coder(t)) return 1;
        stock_remember(a); update_last_header_values(b);
        b->c.bytestream_start=a->c.bytestream_start; b->c.bytestream_end=a->c.bytestream_end; b->c.bytestream=a->c.bytestream;
        if (memcmp(a,b,sizeof(*a))) { fprintf(stderr,"Snow header state differs on trial %d\n",t); return 1; }
    }
    puts("49,152 signed and run symbols and 512 intra/inter header+history transitions match stock"); return 0;
}
