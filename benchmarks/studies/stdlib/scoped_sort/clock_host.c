#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static uint64_t started,elapsed;
static uint64_t now(void) {
    struct timespec t;clock_gettime(CLOCK_MONOTONIC_RAW,&t);
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
bool sort_clock_begin(uint64_t cut) { (void)cut; started=now();return true; }
bool sort_clock_end(uint64_t cut) { (void)cut; elapsed+=now()-started;return true; }
extern bool vive_sort_case(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
int main(int argc,char **argv) {
    assert(argc==6);
    uint64_t n=strtoull(argv[1],NULL,10),cut=strtoull(argv[2],NULL,10);
    uint64_t which=strtoull(argv[3],NULL,10),shape=strtoull(argv[4],NULL,10);
    uint64_t reps=strtoull(argv[5],NULL,10),sum=0;
    for(uint64_t i=0;i<reps;++i) {
        uint64_t digest=0;assert(vive_sort_case(n,cut,which,shape,&digest));sum+=digest;
    }
    printf("%" PRIu64 " %" PRIu64 "\n",sum,elapsed);
}
