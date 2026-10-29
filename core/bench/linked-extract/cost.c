#define _POSIX_C_SOURCE 200809L
#include <assert.h>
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
void list_start(void) { start_ns = now(); }
void list_stop(void) { elapsed_ns += now() - start_ns; }
extern bool vive_measure_extract(uint64_t, uint64_t, uint64_t, uint64_t *);
int main(int argc, char **argv) {
    assert(argc == 5);
    uint64_t n = strtoull(argv[1], NULL, 10), mask = strtoull(argv[2], NULL, 10);
    uint64_t limit = strtoull(argv[3], NULL, 10), calls = strtoull(argv[4], NULL, 10), digest = 0;
    for (uint64_t i = 0; i < calls; ++i) {
        uint64_t one = 0;
        assert(vive_measure_extract(n, mask, limit, &one));
        digest += one;
    }
    printf("%"PRIu64" %"PRIu64"\n", digest, elapsed_ns);
}
