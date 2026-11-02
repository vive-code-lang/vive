#define _POSIX_C_SOURCE 200809L
#include <time.h>
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern bool vive_ranges(const uint8_t*,size_t,uint64_t,uint64_t*);
static uint64_t now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC_RAW,&t));
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    assert(argc==4);
    size_t n=strtoull(argv[1],NULL,10),mode=strtoull(argv[2],NULL,10),reps=strtoull(argv[3],NULL,10);
    uint64_t rounds=mode<2?64:4096,h=0,gold;
    uint8_t *p=malloc(n?n:1);assert(p);memset(p,'a',n);
    const uint8_t unit[]={'a',0xc3,0xa9,0xe7,0x8c,0xab,'x','Z'};
    if(mode&1)for(size_t i=0;i+sizeof unit<=n;i+=sizeof unit)memcpy(p+i,unit,sizeof unit);
    uint64_t start=now();
    for(size_t i=0;i<reps;++i){assert(vive_ranges(p,n,rounds,&gold));h+=gold;}
    uint64_t elapsed=now()-start;
    printf("%"PRIu64" %"PRIu64"\n",h,elapsed);
    free(p);
}