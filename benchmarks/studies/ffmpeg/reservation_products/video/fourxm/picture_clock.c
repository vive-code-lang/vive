// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Clock the same warmed packet interval marked by the original one-picture observer.
#include <stdio.h>
#include <time.h>
#include <valgrind/callgrind.h>

static struct timespec wall_start, cpu_start;

static void begin_picture(void)
{
    clock_gettime(CLOCK_MONOTONIC, &wall_start);
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &cpu_start);
}

static long long elapsed(struct timespec start, struct timespec end)
{
    return (end.tv_sec - start.tv_sec) * 1000000000LL + end.tv_nsec - start.tv_nsec;
}

static void end_picture(void)
{
    struct timespec cpu_end, wall_end;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &cpu_end);
    clock_gettime(CLOCK_MONOTONIC, &wall_end);
    printf("PICTURE_CLOCK %lld %lld\n", elapsed(wall_start, wall_end), elapsed(cpu_start, cpu_end));
}

#undef CALLGRIND_START_INSTRUMENTATION
#undef CALLGRIND_ZERO_STATS
#undef CALLGRIND_DUMP_STATS_AT
#undef CALLGRIND_STOP_INSTRUMENTATION
#define CALLGRIND_START_INSTRUMENTATION ((void)0)
#define CALLGRIND_ZERO_STATS begin_picture()
#define CALLGRIND_DUMP_STATS_AT(label) end_picture()
#define CALLGRIND_STOP_INSTRUMENTATION ((void)0)
#include "classic.c"
