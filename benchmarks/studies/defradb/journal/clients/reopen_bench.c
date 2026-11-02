#define _GNU_SOURCE
#include "store.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sys/resource.h>

static uint64_t nanoseconds(clockid_t clock) {
    struct timespec t;
    if (clock_gettime(clock, &t)) exit(4);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static int reopen(const char *path) {
    return natural_store_open(path) && natural_store_count() == 1197 && natural_store_close();
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned runs = (unsigned)strtoul(argv[2], NULL, 10);
    unsigned warmups = (unsigned)strtoul(argv[3], NULL, 10);
    for (unsigned i = 0; i < warmups; ++i)
        if (!reopen(argv[1])) return 3;
    struct rusage first, last;
    if (getrusage(RUSAGE_SELF, &first)) return 4;
    uint64_t wall = nanoseconds(CLOCK_MONOTONIC_RAW);
    uint64_t cpu = nanoseconds(CLOCK_PROCESS_CPUTIME_ID);
    for (unsigned i = 0; i < runs; ++i)
        if (!reopen(argv[1])) return 3;
    cpu = nanoseconds(CLOCK_PROCESS_CPUTIME_ID) - cpu;
    wall = nanoseconds(CLOCK_MONOTONIC_RAW) - wall;
    if (getrusage(RUSAGE_SELF, &last)) return 4;
    printf("{\"rows\":1197,\"bytes\":1476,\"iterations\":%u,\"warmups\":%u,"
           "\"voluntary\":%ld,\"involuntary\":%ld,\"result\":\"%u\",\"cpu_ns\":%" PRIu64 ",\"wall_ns\":%" PRIu64 "}\n",
           runs, warmups, last.ru_nvcsw-first.ru_nvcsw, last.ru_nivcsw-first.ru_nivcsw, runs, cpu, wall);
    return 0;
}
