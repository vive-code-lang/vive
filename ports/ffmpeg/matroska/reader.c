/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "reader_internal.h"
#include "../opus/packet.h"
#include <string.h>

#ifdef VIVE_MKV_REFUSAL_TEST
#include <stdio.h>
#include <stdlib.h>
#define PREPARE(region) memset(&(region),0xa5,sizeof(region))
static void untouched(const void *region, size_t size)
{
    const uint8_t *p = region;
    for (size_t i = 0; i < size; i++)
        if (p[i] != 0xa5) {
            fputs("refusal modified an output\n",stderr);
            abort();
        }
}
#define CHECK(region) untouched(&(region),sizeof(region))
#else
#define PREPARE(region) ((void)0)
#define CHECK(region) ((void)0)
#endif

static uint64_t le64(const uint8_t *p)
{
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; i++) value |= (uint64_t)p[i] << (8*i);
    return value;
}

const char *mkv_read_metadata(struct MkvReader *r, const uint8_t *src, size_t len, bool prefix)
{
    uint64_t *h=r->header, *selected=r->selected, t[18];
    PREPARE(r->header);
    if (!(prefix ? vive_mkv_open_prefix : vive_mkv_open)(src,len,h,h+1,h+2,h+3,h+4,h+5,h+6)) {
        CHECK(r->header); return "header";
    }
    PREPARE(r->selected);
    if (!vive_mkv_select(src,len,h[1],h[2],selected,selected+1)) { CHECK(r->selected); return "selection"; }
    if (!r->visitor->header(r->ctx,src,(size_t)h[4],h,selected)) return "output";
    uint64_t cursor=h[1];
    for (;;) {
        PREPARE(t);
        if (!vive_mkv_track(src,len,cursor,h[2],t,t+1,t+2,t+3,t+4,t+5,t+6,t+7,t+8,t+9,t+10,t+11,t+12)) {
            CHECK(t); return "track";
        }
        if (!t[1]) return NULL;
        if (t[2]==2) {
            if (!vive_mkv_track_timing(src,len,cursor,t[0],h[3],t[3],t+13,t+14,t+15,t+16,t+17)) return "track timing";
        } else memset(t+13,0,5*sizeof(*t));
        /* mkv_select already checked the at-most-64 unique track numbers. */
        if (r->all || t[1] == selected[t[2]-1])
            r->tracks[r->track_count++] = (struct MkvTrack){t[1], t[9] == VIVE_MKV_PCM_S16LE ? t[4] : 0, t[7], t[8], t[2]==2 ? t[3] : 0, t[14], t[15], t[9]};
        if (!r->visitor->track(r->ctx,t)) return "output";
        cursor=t[0];
    }
}

const char *mkv_deliver_block(struct MkvReader *r, const uint8_t *src, size_t size,
                              uint64_t origin, const uint64_t b[12])
{
    uint8_t table[256*32];
    uint64_t count;
    size_t i=0;
    while (i<r->track_count && r->tracks[i].number!=b[3]) ++i;
    if (i==r->track_count) return "track";
    struct MkvTrack *t=&r->tracks[i];
    PREPARE(table); PREPARE(count);
    size_t capacity=sizeof(table);
#ifdef VIVE_MKV_REFUSAL_TEST
    const char *short_table=getenv("VIVE_TEST_MKV_TABLE_BYTES");
    if (short_table) { size_t n=strtoul(short_table,NULL,10); if (n<capacity) capacity=n; }
#endif
    if (!vive_mkv_laced_frames(src,size,b[7],b[8],b[10],t->pcm_channels,t->lacing,b[4],
                        b[9],t->default_ns,r->header[3],t->delay_ticks,table,capacity,&count)) {
        CHECK(table); CHECK(count); return "lace";
    }
    uint64_t block[12];
    memcpy(block,b,sizeof(block));
    block[4]=le64(table+16);
    for (unsigned j=6;j<=8;j++) block[j]+=origin;
    uint64_t coded[256];
    if (t->codec==VIVE_MKV_OPUS) {
        for (i=0;i<count;i++) {
            const uint8_t *entry=table+i*32;
            if (!vive_opus_packet(src,size,le64(entry),le64(entry+8),coded+i)) return "Opus packet";
        }
    }
    for (i=0;i<count;i++) {
        uint64_t f[8]={0};
        for (unsigned j=0;j<4;j++) f[j]=le64(table+i*32+j*8);
        const uint8_t *payload=src+f[0];
        f[0]+=origin;
        if (t->codec==VIVE_MKV_OPUS) f[7]=coded[i];
        if ((b[11] || t->pending_skip) &&
            !vive_mkv_lace_trim(b[11],t->rate,t->pending_skip,f+4,f+5,f+6)) return "padding";
        if (!r->visitor->frame(r->ctx,payload,(size_t)f[1],block,f)) return "output";
        t->pending_skip=0;
    }
    return NULL;
}

const char *vive_mkv_visit_borrowed(const uint8_t *src, size_t len, bool all,
                                    const struct ViveMkvBorrowVisitor *v, void *ctx)
{
    struct MkvReader r={.visitor=v,.ctx=ctx,.all=all};
    const char *error=mkv_read_metadata(&r,src,len,false);
    if (error) return error;
    uint64_t *h=r.header, cursor=h[4], bound=0, base=0, b[12];
    for (;;) {
        PREPARE(b);
        if (!vive_mkv_packet_detail(src,len,h[0],cursor,bound,base,r.selected[0],r.selected[1],h[1],h[2],all,
                             b,b+1,b+2,b+3,b+4,b+5,b+6,b+7,b+8,b+9,b+10,b+11)) {
            CHECK(b); return "packet";
        }
        if (!b[3]) return NULL;
        error=mkv_deliver_block(&r,src,len,0,b);
        if (error) return error;
        cursor=b[0]; bound=b[1]; base=b[2];
    }
}

struct OffsetVisitor { const struct ViveMkvVisitor *v; void *ctx; };
static bool offset_header(void *opaque,const uint8_t *src,size_t len,const uint64_t h[7],const uint64_t s[2])
{
    (void)src; (void)len;
    struct OffsetVisitor *o=opaque;
    return o->v->header(o->ctx,h,s);
}
static bool offset_track(void *opaque,const uint64_t t[18])
{
    struct OffsetVisitor *o=opaque;
    return o->v->track(o->ctx,t);
}
static bool offset_frame(void *opaque,const uint8_t *src,size_t len,const uint64_t b[12],const uint64_t f[8])
{
    (void)src; (void)len;
    struct OffsetVisitor *o=opaque;
    return o->v->frame(o->ctx,b,f);
}
static const char *visit(const uint8_t *src,size_t len,const struct ViveMkvVisitor *v,void *ctx,bool all)
{
    const struct ViveMkvBorrowVisitor callbacks={offset_header,offset_track,offset_frame};
    struct OffsetVisitor o={v,ctx};
    return vive_mkv_visit_borrowed(src,len,all,&callbacks,&o);
}
const char *vive_mkv_visit(const uint8_t *src, size_t len, const struct ViveMkvVisitor *v, void *ctx)
{
    return visit(src,len,v,ctx,false);
}

const char *vive_mkv_visit_all(const uint8_t *src, size_t len, const struct ViveMkvVisitor *v, void *ctx)
{
    return visit(src,len,v,ctx,true);
}
