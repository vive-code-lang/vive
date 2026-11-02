#include <time.h>

static struct timespec start;
static void record(const char *name) {
    struct timespec stop;
    clock_gettime(CLOCK_MONOTONIC, &stop);
    int64_t ns = (stop.tv_sec - start.tv_sec) * INT64_C(1000000000) + stop.tv_nsec - start.tv_nsec;
    printf("clock %s %" PRId64 "\n", name, ns);
}

#define CALLGRIND_ZERO_STATS ((void)0)
#define CALLGRIND_START_INSTRUMENTATION clock_gettime(CLOCK_MONOTONIC, &start)
#define CALLGRIND_DUMP_STATS_AT(name) record(name)
#define CALLGRIND_STOP_INSTRUMENTATION ((void)0)
