/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "config.h"
#include "libavcodec/hevc/hevcdec.h"
#include "hevc_block_syntax.h"

typedef struct Trace {
    HEVCLocalContext lc;
    unsigned events[96], used, sequence, merge, kind;
} Trace;

static unsigned bin(Trace *t, unsigned op, unsigned depth)
{
    unsigned i = t->used++;
    t->events[i] = op;
    t->sequence = t->sequence * 1664525 + 1013904223;
    switch (op) {
    case 0: return (t->merge >> i) & 1;
    case 1: return t->kind % 3;
    case 2: return (t->sequence >> 21) & ((1 << (FFMIN(depth, 10) - 5)) - 1);
    case 3: return t->sequence >> 31;
    case 4: return t->sequence >> 27;
    default: return t->sequence >> 30;
    }
}

#define ff_hevc_sao_merge_flag_decode(lc) bin((Trace *)(lc), 0, 0)
#define ff_hevc_sao_type_idx_decode(lc) bin((Trace *)(lc), 1, 0)
#define ff_hevc_sao_offset_abs_decode(lc,d) bin((Trace *)(lc), 2, d)
#define ff_hevc_sao_offset_sign_decode(lc) bin((Trace *)(lc), 3, 0)
#define ff_hevc_sao_band_position_decode(lc) bin((Trace *)(lc), 4, 0)
#define ff_hevc_sao_eo_class_decode(lc) bin((Trace *)(lc), 5, 0)
#include "stock_sao.inc"

#define BIN(name,op) bool ff_vive_hsao_##name(uint64_t j, uint64_t *o) \
    { *o = bin((Trace *)(uintptr_t)j, op, 0); return true; }
BIN(merge,0) BIN(kind,1) BIN(sign,3) BIN(position,4) BIN(class,5)
bool ff_vive_hsao_abs(uint64_t j, uint64_t d, uint64_t *o)
{ *o = bin((Trace *)(uintptr_t)j, 2, d); return true; }

static void fill(SAOParams *p, int k)
{
    memset(p, 0xd3, sizeof(*p));
    for (int c = 0; c < 3; c++) {
        p->type_idx[c] = (k+c) % 3;
        p->band_position[c] = 31 - c;
        p->eo_class[c] = (k+c) & 3;
        for (int i = 0; i < 4; i++) {
            p->offset_abs[c][i] = (k+c+i) % 4;
            p->offset_sign[c][i] = (k+c+i) % 2;
        }
    }
}

int main(void)
{
    static HEVCContext decoder;
    static HEVCLayerContext layer;
    static HEVCPPS pps;
    static HEVCSPS sps;
    static Trace a, b;
    unsigned count = 0;
    const int depths[] = { 8, 9, 10, 12 };
    sps.ctb_width = 2;
    a.lc.parent = b.lc.parent = &decoder;
    for (int i = 0; i < 4; i++)
    for (int chroma = 0; chroma < 2; chroma++)
    for (int flags = 0; flags < 8; flags++)
    for (int edges = 0; edges < 4; edges++)
    for (int merge = 0; merge < 4; merge++)
    for (int kind = 0; kind < 3; kind++) {
        SAOParams ref[4], out[4];
        for (int j = 0; j < 4; j++) fill(ref+j, j+kind);
        memcpy(out,ref,sizeof(ref));
        uint8_t *f = decoder.sh.slice_sample_adaptive_offset_flag;
        for (int j = 0; j < 3; j++) f[j] = (flags >> j) & 1;
        sps.chroma_format_idc = chroma;
        sps.bit_depth = depths[i];
        pps.log2_sao_offset_scale_luma = i & 1;
        pps.log2_sao_offset_scale_chroma = i >> 1;
        a.lc.ctb_left_flag = edges & 1;
        a.lc.ctb_up_flag = edges >> 1;
        a.sequence = b.sequence = 72;
        a.merge = b.merge = merge; a.kind = b.kind = kind;
        a.used = b.used = 0;
        layer.sao = ref;
        hls_sao_param(&a.lc,&layer,&pps,&sps,1,1);
        const SAOParams *l = edges & 1 ? out+2 : NULL, *u = edges & 2 ? out+1 : NULL;
        bool ok= vive_hevc_sao_params((uintptr_t)&b,(uint8_t *)(out+3),sizeof(*out),
            (const uint8_t *)l,l ? sizeof(*l) : 0,(const uint8_t *)u,u ? sizeof(*u) : 0,f,3,
            chroma,depths[i],i & 1,i >> 1,HAVE_BIGENDIAN,offsetof(SAOParams,offset_abs),
            offsetof(SAOParams,offset_sign),offsetof(SAOParams,band_position),
            offsetof(SAOParams,eo_class),offsetof(SAOParams,offset_val),offsetof(SAOParams,type_idx));
        if (!ok || a.used != b.used || memcmp(a.events,b.events,a.used*sizeof(*a.events))
                || memcmp(ref,out,sizeof(ref))) {
            fprintf(stderr,"SAO depth %d format %d flags %d edges %d merge %d kind %d\n",
                    depths[i],chroma,flags,edges,merge,kind);
            return 1;
        }
        count++;
    }
    printf("%u SAO records, untouched fields and CABAC traces matched stock\n",count);
    return 0;
}
