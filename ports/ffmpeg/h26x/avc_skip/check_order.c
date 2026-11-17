/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavcodec/h264dec.h"
#include "avc_skip_adapter.h"

enum Phase { NEIGHBOURS, CACHES, DIRECT, PREDICT, WRITEBACK };
typedef struct Event {
    unsigned phase, input_kind, picture_kind, slice, quantizer;
    uint8_t counts[48];
    int was_skipped;
} Event;
static struct { Event choices[5]; unsigned used; } steps[2];
static unsigned side, direct_result;

static void record(const H264Context *h, H264SliceContext *s, enum Phase op, unsigned kind)
{
    if (steps[side].used == 5) abort();
    Event *e = &steps[side].choices[steps[side].used++];
    e->phase = op;
    e->input_kind = kind;
    e->picture_kind = h->cur_pic.mb_type[s->mb_xy];
    e->slice = h->slice_table[s->mb_xy];
    e->quantizer = h->cur_pic.qscale_table[s->mb_xy];
    e->was_skipped = s->prev_mb_skipped;
    memcpy(e->counts,h->non_zero_count[s->mb_xy],sizeof(e->counts));
}

static void neighbors(const H264Context *h,H264SliceContext *s,int kind)
{ record(h,s,NEIGHBOURS,kind); }
static void caches(const H264Context *h,H264SliceContext *s,int kind)
{ record(h,s,CACHES,kind); }
static void predict(const H264Context *h,H264SliceContext *s)
{ record(h,s,PREDICT,0); }
static void writeback(const H264Context *h,H264SliceContext *s,int kind)
{ record(h,s,WRITEBACK,kind); }
static void direct(const H264Context *h,H264SliceContext *s,int *kind)
{
    record(h,s,DIRECT,*kind);
    *kind = direct_result;
}

#define fill_decode_neighbors neighbors
#define fill_decode_caches caches
#define pred_pskip_motion predict
#define write_back_motion writeback
#define ff_h264_pred_direct_motion direct
#include "stock_skip.inc"
#include "avc_skip_host.h"

static struct Fixture {
    H264Context h;
    H264SliceContext sl;
    uint32_t picture[3];
    uint16_t slices[3];
    int8_t qscale[3];
    uint8_t nnz[3][48];
} fixtures[2];

int main(void)
{
    static const FFViveSkipOps ops = {neighbors,caches,predict,writeback};
    static const unsigned direct_types[] = {0x3008,0x1100,0xf140,0x27808};
    unsigned cases=0,observations=0;
    for (int field=0;field<2;field++)
    for (int b=0;b<2;b++)
    for (int spatial=0;spatial<2;spatial++)
    for (size_t mode=0;mode<FF_ARRAY_ELEMS(direct_types);mode++) {
        memset(steps,0,sizeof(steps));
        direct_result = direct_types[mode];
        for (side=0;side<2;side++) {
            struct Fixture *f = &fixtures[side];
            f->h.cur_pic.mb_type = f->picture;
            f->h.cur_pic.qscale_table = f->qscale;
            f->h.slice_table = f->slices;
            f->h.non_zero_count = f->nnz;
            memset(f->picture,0x12,sizeof(f->picture));
            memset(f->qscale,0x21,sizeof(f->qscale));
            memset(f->slices,0x76,sizeof(f->slices));
            memset(f->nnz,0xa3,sizeof(f->nnz));
            f->sl.mb_xy=1;
            f->sl.slice_num=9;
            f->sl.qscale=17;
            f->sl.prev_mb_skipped = mode&1;
            f->sl.mb_field_decoding_flag=field;
            f->sl.slice_type_nos=b?AV_PICTURE_TYPE_B:AV_PICTURE_TYPE_P;
            f->sl.direct_spatial_mv_pred=spatial;
            if (side) ff_vive_avc_run_skip(&f->h,&f->sl,&ops);
            else stock_skip(&f->h,&f->sl);
        }
        struct Fixture *a=&fixtures[0], *bctx=&fixtures[1];
        if (memcmp(steps,steps+1,sizeof(steps[0])) ||
            memcmp(a->picture,bctx->picture,sizeof(a->picture)) ||
            memcmp(a->slices,bctx->slices,sizeof(a->slices)) ||
            memcmp(a->qscale,bctx->qscale,sizeof(a->qscale)) ||
            memcmp(a->nnz,bctx->nnz,sizeof(a->nnz)) ||
            a->sl.prev_mb_skipped!=bctx->sl.prev_mb_skipped) {
            fprintf(stderr,"field=%d B=%d spatial=%d direct=%x\n",field,b,spatial,direct_result);
            return 1;
        }
        cases++;
        observations+=steps[0].used;
    }
    printf("Matched %u skipped macroblocks and %u ordered dependency-entry snapshots.\n",cases,observations);
    return 0;
}
