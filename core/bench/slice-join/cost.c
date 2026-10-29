#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
#include <time.h>
#ifdef JOIN_IR
#include <valgrind/callgrind.h>
#endif

static uint64_t start_time, elapsed;
static uint64_t now(void) {
    struct timespec clock;
    assert(!clock_gettime(CLOCK_MONOTONIC_RAW,&clock));
    return (uint64_t)clock.tv_sec*1000000000 + clock.tv_nsec;
}
void join_start(void) {
#ifdef JOIN_IR
    CALLGRIND_START_INSTRUMENTATION;
#else
    start_time=now();
#endif
}
void join_stop(void) {
#ifdef JOIN_IR
    CALLGRIND_STOP_INSTRUMENTATION;
    ++elapsed;
#else
    elapsed+=now()-start_time;
#endif
}
extern bool vive_measure_join(uint64_t,uint64_t,uint64_t,uint64_t*);
int main(int argc,char **argv) {
    assert(argc==5);
    uint64_t rows=strtoull(argv[1],NULL,10), width=strtoull(argv[2],NULL,10);
    uint64_t gap=strtoull(argv[3],NULL,10), calls=strtoull(argv[4],NULL,10), digest=0;
    for(uint64_t i=0;i<calls;++i) {
        uint64_t value=0;
        assert(vive_measure_join(rows,width,gap,&value));
        digest+=value;
    }
    printf("%"PRIu64" %"PRIu64"\n",digest,elapsed);
}
