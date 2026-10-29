#define _GNU_SOURCE
#define VIVE_CLOCK
#include "cost.c"
#include <time.h>

static uint64_t started, elapsed;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec;
}
void resize_clock_start(void) { started = now(); }
void resize_clock_stop(void) { elapsed += now()-started; }

int main(int argc, char **argv) {
    assert(argc == 4);
    size_t n = strtoull(argv[1],0,10), op = strtoull(argv[2],0,10);
    size_t reps = strtoull(argv[3],0,10);
    size_t method = op / 3, scenario = op % 3;
    size_t cap = scenario == 0 ? 2*n+2 : n;
    size_t target = scenario == 2 ? n/2 : n+n/2;
#ifdef RING
    size_t pivot = n/4;
#else
    size_t pivot = 0;
#endif
    uint64_t digest = 0;
    for (size_t i = 0; i < reps; ++i)
        digest += one_resize(n, cap, pivot, target, method);
    printf("%"PRIu64" %"PRIu64"\n", digest, elapsed);
}
