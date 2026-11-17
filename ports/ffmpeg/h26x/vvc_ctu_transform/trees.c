/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include VVC_STOCK_CTU
#include "vive_vvc_ctu_transform.h"

enum { PITCH = 48, AREA = PITCH * PITCH, COEFFS = 3 * 128 * 128 };
typedef struct Observation {
    int x, y, w, h, n, available[2];
    struct { int x,y,w,h,lw,lh,c,coeff; } block[3];
} Observation;
typedef struct Picture {
    uint8_t w[2][AREA], h[2][AREA];
    Observation units[256];
    ptrdiff_t coeffs;
    int status, n;
} Picture;

static void observe(Picture *p, unsigned shape, int checked)
{
    static VVCFrameContext fc;
    static VVCLocalContext lc;
    static VVCSPS sps;
    static H266RawSPS raw;
    static VVCPPS pps;
    static CodingUnit cu;
    static int coeff[COEFFS];
    unsigned q = shape;
    int w = 4 << (q % 6); q /= 6;
    int h = 4 << (q % 6); q /= 6;
    int limit = 16 << (q % 3); q /= 3;
    int format = q % 4; q /= 4;
    int tree = q % 3;
    int x = (shape % 3) * 4, y = (shape % 5) * 2;
    memset(p,0,sizeof(*p));
    memset(&cu,0,sizeof(cu));
    lc.fc = &fc; lc.cu = &cu; lc.coeffs = coeff;
    fc.ps.sps = &sps; fc.ps.pps = &pps; sps.r = &raw;
    raw.sps_chroma_format_idc = format;
    sps.hshift[1] = sps.hshift[2] = format == 1 || format == 2;
    sps.vshift[1] = sps.vshift[2] = format == 1;
    sps.max_tb_size_y = limit; cu.tree_type = tree;
    pps.min_tu_width = PITCH; pps.min_tu_height = PITCH;
    for (int i = 0; i < 2; i++) {
        fc.tab.tb_width[i] = p->w[i]; fc.tab.tb_height[i] = p->h[i];
    }
    fc.tu_pool = av_refstruct_pool_alloc(sizeof(TransformUnit),0);
    av_assert0(fc.tu_pool);
    if (checked) {
        uint64_t status;
        av_assert0(vive_vvc_ctu_transform((uintptr_t)&lc,x,y,w,h,0,1,(uint64_t)AVERROR_INVALIDDATA,&status));
        p->status = (int)(int64_t)status;
    } else {
        p->status = skipped_transform_tree(&lc,x,y,w,h);
    }
    p->coeffs = lc.coeffs - coeff;
    while (cu.tus.head) {
        TransformUnit *tu = cu.tus.head;
        cu.tus.head = tu->next;
        av_assert0(p->n < FF_ARRAY_ELEMS(p->units));
        Observation *o = &p->units[p->n++];
        o->x=tu->x0; o->y=tu->y0; o->w=tu->width; o->h=tu->height;
        o->n=tu->nb_tbs; o->available[0]=tu->avail[0]; o->available[1]=tu->avail[1];
        for (int i=0;i<tu->nb_tbs;i++) {
            const TransformBlock *b=&tu->tbs[i];
            o->block[i].x=b->x0; o->block[i].y=b->y0; o->block[i].w=b->tb_width; o->block[i].h=b->tb_height;
            o->block[i].lw=b->log2_tb_width; o->block[i].lh=b->log2_tb_height; o->block[i].c=b->c_idx;
            o->block[i].coeff=b->coeffs-coeff;
        }
        av_refstruct_unref(&tu);
    }
    av_refstruct_pool_uninit(&fc.tu_pool);
}
int main(void)
{
    static Picture ref, actual;
    unsigned count=0, nodes=0;
    for (unsigned i=0;i<6*6*3*4*3;i++) {
        observe(&ref,i,0); observe(&actual,i,1);
        if (memcmp(&ref,&actual,sizeof(ref))) {
            fprintf(stderr,"transform tree %u differs, %d vs %d units\n",i,ref.n,actual.n);
            return 1;
        }
        count++; nodes+=ref.n;
    }
    printf("%u complete transform trees and %u pooled units matched with component tables and coefficient offsets\n",count,nodes);
    return 0;
}
