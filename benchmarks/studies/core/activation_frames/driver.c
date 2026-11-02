#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

bool RUN(uint64_t depth,uint64_t *out);
#ifdef COUNT_ALLOC
extern uint64_t acquired,released;
#endif
static uint64_t tick(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*1000000000u + t.tv_nsec;
}
int main(int argc,char **argv) {
    if(argc!=3) return 3;
    uint64_t depth=strtoull(argv[1],NULL,10),reps=strtoull(argv[2],NULL,10);
    uint64_t checksum=0,v=0;
    if(!RUN(depth,&v) || v!=5+10*(depth/2)+(depth&1)*7) return 2;
    uint64_t start=tick();
    for(uint64_t i=0;i<reps;++i) {
        if(!RUN(depth,&v)) return 1;
        checksum+=v;
    }
    uint64_t elapsed=tick()-start;
    if(checksum!=reps*(5+10*(depth/2)+(depth&1)*7)) return 4;
#ifdef COUNT_ALLOC
    if(acquired!=(reps+1)*depth || acquired!=released) return 5;
    printf("%llu %llu ",(unsigned long long)acquired,(unsigned long long)released);
#endif
    printf("%llu %llu\n",(unsigned long long)elapsed,(unsigned long long)checksum);
    return 0;
}
