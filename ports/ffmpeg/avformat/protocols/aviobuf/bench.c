/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "libavformat/avio.h"
#include "libavutil/mem.h"

typedef struct { uint8_t ring[65536]; unsigned offset; uint64_t observed; } Memory;

static int source(void *opaque, uint8_t *dst, int n)
{
    Memory *m = opaque;
    unsigned first = 65536 - m->offset;
    if (first > n) first = n;
    memcpy(dst, m->ring + m->offset, first);
    memcpy(dst + first, m->ring, n-first);
    m->offset = (m->offset+n)&65535;
    return n;
}
static int sink(void *opaque, const uint8_t *data, int n)
{
    Memory *m = opaque;
    m->observed += (uint64_t)n + data[0] + data[n-1];
    return n;
}
static uint64_t ticks(clockid_t clock)
{
    struct timespec t; clock_gettime(clock, &t);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    int count=atoi(argv[2]); const char *op=argv[1];
    int writing=op[0]=='w'; Memory m={0};
    for (size_t i=0;i<sizeof(m.ring);++i) m.ring[i]=(i*39+i/256)&255;
    AVIOContext *s=avio_alloc_context(av_malloc(32768),32768,writing,&m,
                                      writing?NULL:source,writing?sink:NULL,NULL);
    if (!s) return 3;
    uint64_t sum=0, wall=ticks(CLOCK_MONOTONIC), cpu=ticks(CLOCK_PROCESS_CPUTIME_ID);
    if (!strcmp(op,"r8")) {
        for (int i=0;i<count;++i) sum+=avio_r8(s);
    } else if (!strcmp(op,"w8")) {
        for (int i=0;i<count;++i) avio_w8(s,i&255);
    } else if (!strcmp(op,"rl32")) {
        for (int i=0;i<count;++i) sum+=avio_rl32(s);
    } else if (!strcmp(op,"wb32")) {
        for (int i=0;i<count;++i) avio_wb32(s,((unsigned)i<<16)^i);
    } else {
        int n=atoi(op+1); uint8_t bytes[4096]; memcpy(bytes,m.ring,sizeof(bytes));
        if (writing) {
            for (int i=0;i<count;++i) avio_write(s,bytes,n);
        } else {
            for (int i=0;i<count;++i) {
                if (avio_read(s,bytes,n)!=n) return 4;
                sum+=bytes[n-1];
            }
        }
    }
    if (writing) avio_flush(s);
    cpu=ticks(CLOCK_PROCESS_CPUTIME_ID)-cpu;wall=ticks(CLOCK_MONOTONIC)-wall;
    printf("%"PRIu64" %"PRIu64" %"PRIu64"\n",sum+m.observed,wall,cpu);
    av_freep(&s->buffer);avio_context_free(&s);return 0;
}
