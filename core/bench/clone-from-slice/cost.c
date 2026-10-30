#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifdef CLONE_INSTRUCTIONS
#include <valgrind/callgrind.h>
#endif

static uint64_t start, elapsed;
static uint64_t now(void) {
    struct timespec t; assert(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
bool clone_clock_start(uint64_t mode) {
    (void)mode;
    start=now();
#ifdef CLONE_INSTRUCTIONS
    CALLGRIND_START_INSTRUMENTATION;
#endif
    return true;
}
bool clone_clock_stop(uint64_t mode) {
    (void)mode;
#ifdef CLONE_INSTRUCTIONS
    CALLGRIND_STOP_INSTRUMENTATION;
#endif
    elapsed+=now()-start;
    return true;
}
#ifdef VIVE_CLONE
typedef bool (*Clone)(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_clone_word(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
extern bool vive_clone_held(uint8_t *,size_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#else
extern uint64_t stock_clone(uint64_t,uint64_t,uint64_t,uint64_t);
#endif
int main(int argc,char **argv) {
    assert(argc==6);
    uint64_t n=strtoull(argv[1],0,10), lo=strtoull(argv[2],0,10), hi=strtoull(argv[3],0,10);
    uint64_t mode=strtoull(argv[4],0,10), calls=strtoull(argv[5],0,10),total=0;
#ifdef VIVE_CLONE
    uint64_t m=hi-lo,len=n+m+2,*image=malloc(len*8); assert(image);
    Clone run=mode ? vive_clone_held : vive_clone_word;
#endif
    for(uint64_t i=0;i<calls;++i) {
#ifdef VIVE_CLONE
        uint64_t flag=0,digest=17;
        assert(run((uint8_t*)image,len*8,n,m,lo,hi,UINT64_MAX,mode,&flag) && flag==11 && image[1]==m);
        for(uint64_t k=2;k<len;++k)digest=digest*131+image[k];
        total+=digest;
#else
        total+=stock_clone(n,lo,hi,mode);
#endif
    }
#ifdef VIVE_CLONE
    free(image);
#endif
    printf("%"PRIu64" %"PRIu64"\n",total,elapsed);
}
