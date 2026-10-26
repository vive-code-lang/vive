/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "matroska.h"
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

struct Track {
    uint64_t number, pcm_channels, default_ns, lacing;
};

static const char *visit(const uint8_t *src, size_t len, const struct ViveMkvVisitor *v,
                         void *ctx, bool all)
{
    uint64_t h[7], selected[2], t[13], b[11];
    /* mkv_select admits at most 64 distinct track numbers. */
    struct Track tracks[64];
    size_t count_tracks = 0;
    PREPARE(h);
    if (!vive_mkv_open(src,len,h,h+1,h+2,h+3,h+4,h+5,h+6)) { CHECK(h); return "header"; }
    PREPARE(selected);
    if (!vive_mkv_select(src,len,h[1],h[2],selected,selected+1)) { CHECK(selected); return "selection"; }
    if (!v->header(ctx,h,selected)) return "output";
    uint64_t cursor = h[1];
    for (;;) {
        PREPARE(t);
        if (!vive_mkv_track(src,len,cursor,h[2],t,t+1,t+2,t+3,t+4,t+5,t+6,t+7,t+8,t+9,t+10,t+11,t+12)) {
            CHECK(t); return "track";
        }
        if (!t[1]) break;
        if (all || t[1] == selected[t[2]-1])
            tracks[count_tracks++] = (struct Track){t[1], t[9] == VIVE_MKV_PCM_S16LE ? t[4] : 0, t[7], t[8]};
        if (!v->track(ctx,t)) return "output";
        cursor = t[0];
    }
    cursor = h[4];
    uint64_t bound = 0, base = 0;
    uint8_t table[256 * 32];
    for (;;) {
        PREPARE(b);
        if (!vive_mkv_packet(src,len,h[0],cursor,bound,base,selected[0],selected[1],h[1],h[2],all,
                             b,b+1,b+2,b+3,b+4,b+5,b+6,b+7,b+8,b+9,b+10)) {
            CHECK(b); return "packet";
        }
        if (!b[3]) return NULL;
        size_t index = 0;
        while (index < count_tracks && tracks[index].number != b[3]) ++index;
        if (index == count_tracks) return "track";
        const struct Track *track = &tracks[index];
        uint64_t count;
        PREPARE(table); PREPARE(count);
        size_t capacity = sizeof(table);
#ifdef VIVE_MKV_REFUSAL_TEST
        const char *short_table = getenv("VIVE_TEST_MKV_TABLE_BYTES");
        if (short_table) { size_t n = strtoul(short_table,NULL,10); if (n < capacity) capacity = n; }
#endif
        if (!vive_mkv_laces(src,len,b[7],b[8],b[10],track->pcm_channels,track->lacing,b[4],
                            b[9],track->default_ns,h[3],table,capacity,&count)) {
            CHECK(table); CHECK(count); return "lace";
        }
        for (uint64_t i = 0; i < count; i++) {
            uint64_t frame[4];
            for (unsigned j = 0; j < 4; j++) frame[j] = le64(table + i*32 + j*8);
            if (!v->frame(ctx,b,frame)) return "output";
        }
        cursor = b[0]; bound = b[1]; base = b[2];
    }
}


const char *vive_mkv_visit(const uint8_t *src, size_t len, const struct ViveMkvVisitor *v, void *ctx)
{
    return visit(src,len,v,ctx,false);
}

const char *vive_mkv_visit_all(const uint8_t *src, size_t len, const struct ViveMkvVisitor *v, void *ctx)
{
    return visit(src,len,v,ctx,true);
}
