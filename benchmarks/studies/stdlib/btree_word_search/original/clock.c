#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_bound_sweep(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC,&t)) abort();
    return (uint64_t)t.tv_sec*1000000000+t.tv_nsec;
}
int main(int argc,char **argv) {
    if (argc!=6) return 2;
    uint64_t n=strtoull(argv[1],NULL,10),mixed=strtoull(argv[2],NULL,10);
    uint64_t passes=strtoull(argv[3],NULL,10),reps=strtoull(argv[4],NULL,10);
    uint64_t owned=strtoull(argv[5],NULL,10),expected,out,h=0;
    if (!vive_bound_sweep(n,mixed,passes,owned,&expected)) return 1;
    uint64_t begin=now();
    for (uint64_t i=0;i<reps;++i) {
        if (!vive_bound_sweep(n,mixed,passes,owned,&out)) return 1;
        h+=out;
    }
    uint64_t elapsed=now()-begin;
    if (h!=expected*reps) return 1;
    printf("%" PRIu64 " %" PRIu64 "\n",elapsed,h);
}
