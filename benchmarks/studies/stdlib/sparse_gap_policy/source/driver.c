#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
extern bool KERNEL(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
static uint64_t now(clockid_t id) {
    struct timespec v; if(clock_gettime(id,&v)) abort();
    return (uint64_t)v.tv_sec*1000000000+v.tv_nsec;
}
int main(int argc,char **argv) {
    if(argc!=6) return 2;
    uint64_t n=strtoull(argv[1],NULL,10),stride=strtoull(argv[2],NULL,10),cut=strtoull(argv[3],NULL,10),
        extra=strtoull(argv[4],NULL,10),reps=strtoull(argv[5],NULL,10),h=0,digest;
    uint64_t service=now(CLOCK_THREAD_CPUTIME_ID),start=now(CLOCK_MONOTONIC);
    for(uint64_t i=0;i<reps;i++){if(!KERNEL(n,stride,cut,extra,&digest))return 1;h+=digest;}
    uint64_t elapsed=now(CLOCK_MONOTONIC)-start,thread=now(CLOCK_THREAD_CPUTIME_ID)-service;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",h,elapsed,thread);
}
