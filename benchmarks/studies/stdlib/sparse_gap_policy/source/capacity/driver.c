#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool KERNEL(uint64_t, uint64_t, uint64_t *);

static uint64_t now(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) abort();
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10);
    uint64_t mode = strtoull(argv[2], NULL, 10);
    uint64_t count = strtoull(argv[3], NULL, 10);
    uint64_t sum = 0, result;
    uint64_t cpu = now(CLOCK_THREAD_CPUTIME_ID), start = now(CLOCK_MONOTONIC);
    for (uint64_t i = 0; i < count; ++i) {
        if (!KERNEL(n, mode, &result)) return 1;
        sum += result;
    }
    uint64_t elapsed = now(CLOCK_MONOTONIC) - start;
    uint64_t thread = now(CLOCK_THREAD_CPUTIME_ID) - cpu;
    fprintf(stderr, "%" PRIu64 "\n", thread);
    printf("%" PRIu64 " %" PRIu64 "\n", sum, elapsed);
    return 0;
}
