#define _GNU_SOURCE
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_reserve(uint64_t*,size_t,size_t,size_t,size_t,size_t,size_t,uint64_t*);

static uint64_t one(size_t n, unsigned op) {
    size_t cap=n, pivot=n/2, extra=1, turns=0;
    switch (op) {
    case 0: cap=2*n; extra=n/2; break;
    case 1: pivot=0; break;
    case 2: break;
    case 3: pivot=n/4; extra=n/2; break;
    case 4: pivot=3*n/4; extra=n/2; break;
    case 5: extra=2*n+3; break;
    case 6: turns=n/2+1; extra=0; break;
    default: abort();
    }
    uint64_t *out=malloc((n+2)*sizeof(*out));
    out[0]=out[n+1]=UINT64_MAX;
    uint64_t result=UINT64_MAX;
    assert(vive_reserve(out+1,n*sizeof(*out),n,cap,pivot,extra,turns,&result));
    size_t expected_cap=cap;
#ifdef GEOMETRIC
    while (n+extra>expected_cap) expected_cap*=2;
#else
    if (n+extra>cap) expected_cap=n+extra;
#endif
    assert(result==expected_cap && out[0]==UINT64_MAX && out[n+1]==UINT64_MAX);
    uint64_t digest=n;
    for (size_t i=0;i<n;++i) {
        assert(out[i+1]==(i+turns)%n);
        digest=digest*257+out[i+1];
    }
    free(out);
    return digest;
}
#ifdef RING_CLOCK
static uint64_t started,elapsed;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
void ring_start(void) { started=now(); }
void ring_stop(void) { elapsed+=now()-started; }
#endif
int main(int argc,char **argv) {
    assert(argc==3 || argc==4);
    size_t n=strtoull(argv[1],NULL,10), op=strtoull(argv[2],NULL,10);
    size_t calls=argc==4?strtoull(argv[3],NULL,10):1;
    uint64_t digest=0;
    for(size_t i=0;i<calls;++i) digest+=one(n,op);
#ifdef RING_CLOCK
    printf("%"PRIu64" %"PRIu64"\n",digest,elapsed);
#else
    printf("%"PRIu64"\n",digest);
#endif
}
