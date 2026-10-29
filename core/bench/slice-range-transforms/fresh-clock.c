#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_ranges(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t*);
static uint64_t begin_ns, elapsed_ns, started, finished;
static uint64_t now_ns(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW,&t)==0);
    return (uint64_t)t.tv_sec*UINT64_C(1000000000)+(uint64_t)t.tv_nsec;
}
void xatu_copy_clock_start(void) {
    assert(started==finished);
    ++started;
    begin_ns=now_ns();
}
void xatu_copy_clock_stop(void) {
    uint64_t end=now_ns();
    assert(started==finished+1 && end>=begin_ns);
    elapsed_ns+=end-begin_ns;
    ++finished;
}
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    uint64_t n=strtoull(argv[1],NULL,10),mode=strtoull(argv[2],NULL,10),repeats=strtoull(argv[3],NULL,10);
    if(mode>1)return 2;
    uint64_t first=mode ? n/4 : 0, stop=first+n/2, dest=mode ? 0 : n/4, sum=0;
    for(uint64_t i=0;i<repeats;++i) {
        uint64_t result=0;
        if(!vive_ranges(n,0,first,stop,dest,0,2,0,&result))return 1;
        sum+=result;
    }
    assert(started==repeats && finished==repeats);
    printf("%"PRIu64" %"PRIu64"\n",sum,elapsed_ns);
    return 0;
}
