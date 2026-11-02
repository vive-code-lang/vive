#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifdef ALLOCATIONS
#include "alloc_audit.h"
#endif

extern bool ENTRY(uint64_t, uint64_t, uint64_t *);

static uint64_t ns(clockid_t clock) {
    struct timespec value;
    clock_gettime(clock, &value);
    return (uint64_t)value.tv_sec * UINT64_C(1000000000) + (uint64_t)value.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 6) return 1;
    uint64_t n = strtoull(argv[1], 0, 0), mode = strtoull(argv[2], 0, 0);
    uint64_t repeats = strtoull(argv[3], 0, 0), expected = strtoull(argv[4], 0, 0);
    unsigned observed = (unsigned)strtoul(argv[5], 0, 0);
    uint64_t value = 0, sum = 0;
    if (observed) {
#ifdef ALLOCATIONS
        allocation_audit_begin();
#endif
        bool ok = ENTRY(n, mode, &value);
#ifdef ALLOCATIONS
        allocation_audit_end();
#endif
        if (!ok || value != expected) return 2;
        printf("0 0 %" PRIu64 "\n", value);
        return 0;
    }
    if (!ENTRY(n, mode, &value) || value != expected) return 3;
    uint64_t wall = ns(CLOCK_MONOTONIC_RAW), cpu = ns(CLOCK_THREAD_CPUTIME_ID);
    for (uint64_t i = 0; i < repeats; ++i) {
        if (!ENTRY(n, mode, &value)) return 4;
        sum += value;
    }
    cpu = ns(CLOCK_THREAD_CPUTIME_ID) - cpu;
    wall = ns(CLOCK_MONOTONIC_RAW) - wall;
    if (sum != expected * repeats) return 5;
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 "\n", wall, cpu, sum);
    return 0;
}
