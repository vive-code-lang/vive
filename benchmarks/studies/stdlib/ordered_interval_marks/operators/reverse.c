#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <valgrind/callgrind.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t start_ns, elapsed_ns;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}
bool reverse_start(uint64_t mark) { (void)mark; CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS; return true; }
bool reverse_stop(uint64_t mark) { (void)mark; CALLGRIND_STOP_INSTRUMENTATION; elapsed_ns=1; return true; }
typedef bool Reverse(uint64_t, uint64_t, uint64_t, uint64_t *);
extern Reverse vive_reverse_words, vive_reverse_boxes;
int main(int argc, char **argv) {
    assert(argc==6);
    uint64_t n=strtoull(argv[1],NULL,10), cut=strtoull(argv[2],NULL,10);
    uint64_t both=strtoull(argv[3],NULL,10), boxes=strtoull(argv[4],NULL,10);
    uint64_t reps=strtoull(argv[5],NULL,10), digest=0;
    Reverse *operation=boxes ? vive_reverse_boxes : vive_reverse_words;
    for (uint64_t i=0; i<reps; ++i) {
        uint64_t result;
        assert(operation(n,cut,both,&result));
        digest+=result;
    }
    printf("%"PRIu64" %"PRIu64"\n",digest,elapsed_ns);
}
