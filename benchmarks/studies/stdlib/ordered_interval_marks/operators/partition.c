#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <valgrind/callgrind.h>
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t start_ns, elapsed_ns;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
void tree_start(void) { CALLGRIND_START_INSTRUMENTATION; CALLGRIND_ZERO_STATS; }
void tree_stop(void) { CALLGRIND_STOP_INSTRUMENTATION; elapsed_ns = 1; }
extern bool vive_measure_map(uint64_t, uint64_t, uint64_t, uint64_t *);
extern bool vive_measure_set(uint64_t, uint64_t, uint64_t, uint64_t *);
int main(int argc, char **argv) {
    assert(argc == 6);
    uint64_t n = strtoull(argv[1], NULL, 10), mask = strtoull(argv[2], NULL, 10);
    uint64_t shape = strtoull(argv[3], NULL, 10), which = strtoull(argv[4], NULL, 10);
    uint64_t calls = strtoull(argv[5], NULL, 10), digest = 0;
    for (uint64_t i=0; i<calls; ++i) {
        uint64_t one = 0;
        bool ok = which ? vive_measure_set(n,mask,shape,&one) : vive_measure_map(n,mask,shape,&one);
        assert(ok);
        digest += one;
    }
    printf("%"PRIu64" %"PRIu64"\n", digest, elapsed_ns);
}
