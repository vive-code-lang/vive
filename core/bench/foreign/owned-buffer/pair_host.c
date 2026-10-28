#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uintptr_t addresses[2];
static unsigned nalloc, released;
static uintptr_t release_order[2];
static void expect(int ok) { if (!ok) abort(); }
static void *reserve(void *old, size_t size) {
    expect(!old && size==8 && nalloc<2);
    void *p=malloc(size);
    expect(p!=NULL);
    addresses[nalloc++]=(uintptr_t)p;
    return p;
}
static void release(void *p) {
    if (p) {
        expect(released<2);
        release_order[released++]=(uintptr_t)p;
        free(p);
    }
}
#define VV_REALLOC reserve
#define VV_FREE release
#include "provider.c"
#include "pair.c"

int main(void) {
    uint64_t gen,s0,s1,p0,p1,v0,v1;
    unsigned w0,w1,e0,e1;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64
                 " %u %u %u %u",&gen,&s0,&s1,&p0,&p1,&w0,&w1,&e0,&e1)==9) {
        expect(!open_fds && !registry[0].id && !registry[1].id && w0<=8 && w1<=8);
        nalloc=released=issued=joins=releases=ack_while_owned=ack_after_return=0;
        pending_polls=stale_notices=targets_while_other_live=0;
        plans[0]=(struct read_plan){.kind=e0?io_failure:bytes_feed,.bytes=w0,.payload=p0,.first_pending=1,.stale_wire=1};
        plans[1]=(struct read_plan){.kind=e1?io_failure:bytes_feed,.bytes=w1,.payload=p1,.first_pending=1,.stale_wire=1};
        expect(vive_read_pair(gen,s0,s1,&v0,&v1));
        expect(!open_fds && !registry[0].id && !registry[1].id);
        expect(nalloc==2 && released==2 && issued==2 && joins==2 && releases==2);
        expect(pending_polls==2 && stale_notices==2 && ack_while_owned==1 && ack_after_return==0);
        expect(targets_while_other_live==1 && addresses[0]!=addresses[1]);
        expect(release_order[0]==addresses[1] && release_order[1]==addresses[0]);
        for (size_t i=0;i<2;++i)
            expect(addresses[i]==physical[i].original && addresses[i]==physical[i].kernel && addresses[i]==physical[i].returned);
        printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIuPTR " %" PRIuPTR,gen,v0,v1,addresses[0],addresses[1]);
        for (size_t i=0;i<2;++i)
            printf(" %" PRIuPTR " %" PRIuPTR " %" PRIuPTR " %" PRIdMAX " %d",physical[i].original,
                   physical[i].kernel,physical[i].returned,(intmax_t)physical[i].read_count,physical[i].read_error);
        printf(" %d",(int)getpid());
        for (size_t i=0;i<2;++i)
            printf(" %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64,(int)physical[i].tid,
                   physical[i].read_started,physical[i].read_completed,physical[i].joined,physical[i].published);
        printf(" %" PRIuPTR " %" PRIuPTR " %u %u %u\n",release_order[0],release_order[1],
               issued,joins,targets_while_other_live);
    }
    return ferror(stdin)!=0;
}
