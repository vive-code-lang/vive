#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifdef STOCK_MODE
extern bool stock_history(uint64_t,uint64_t,uint64_t,size_t,uint64_t,uint64_t *);
#define RUN(n,s,c,r,h) stock_history(STOCK_MODE,n,s,c,r,h)
#else
extern bool vive_history(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
#define RUN(n,s,c,r,h) vive_history(n,s,c,r,h)
#endif
static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    uint64_t n=strtoull(argv[1],0,10), seed=strtoull(argv[2],0,10);
    uint64_t reserve=strtoull(argv[3],0,10), repetitions=strtoull(argv[4],0,10), digest=0;
    for(unsigned i=0;i<4;++i) if(!RUN(n,seed,reserve?n:0,reserve,&digest)) return 1;
    uint64_t start=now();
    for(uint64_t i=0;i<repetitions;++i) if(!RUN(n,seed,reserve?n:0,reserve,&digest)) return 1;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", digest,repetitions,now()-start);
    return 0;
}
