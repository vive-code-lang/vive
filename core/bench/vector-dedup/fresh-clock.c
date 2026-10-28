#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool KERNEL(uint64_t n,uint64_t mode,uint64_t *out);
static uint64_t begin_ns,elapsed_ns,starts,stops;
static uint64_t now_ns(void) {
    struct timespec time;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW,&time)==0);
    return (uint64_t)time.tv_sec*UINT64_C(1000000000)+(uint64_t)time.tv_nsec;
}
void xatu_dedup_clock_start(void) {
    assert(starts==stops);
    ++starts;
    begin_ns=now_ns();
}
void xatu_dedup_clock_stop(void) {
    uint64_t end=now_ns();
    assert(starts==stops+1 && end>=begin_ns);
    elapsed_ns+=end-begin_ns;
    ++stops;
}

int main(int argc,char **argv) {
    if (argc!=4) return 1;
    uint64_t n=strtoull(argv[1],NULL,10);
    uint64_t mode=strtoull(argv[2],NULL,10);
    uint64_t repeats=strtoull(argv[3],NULL,10);
    uint64_t sum=0;
    for (uint64_t i=0;i<repeats;++i) {
        uint64_t result=0;
        if (!KERNEL(n,mode,&result)) return 2;
        sum+=result;
    }
    assert(starts==repeats && stops==repeats);
    printf("%"PRIu64" %"PRIu64"\n",sum,elapsed_ns);
    return 0;
}
