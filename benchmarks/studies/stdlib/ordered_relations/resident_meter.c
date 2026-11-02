#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <time.h>
#ifdef MARK_QUERY_INSTRUCTIONS
#include <valgrind/callgrind.h>
#endif

static uint64_t started;
static uint64_t elapsed;

static uint64_t nanoseconds(void) {
    struct timespec point;
    clock_gettime(CLOCK_MONOTONIC_RAW, &point);
    return (uint64_t)point.tv_sec * UINT64_C(1000000000) + (uint64_t)point.tv_nsec;
}

bool ordered_query_begin(uint64_t mode) {
    (void)mode;
#ifdef MARK_QUERY_INSTRUCTIONS
    CALLGRIND_TOGGLE_COLLECT;
#else
    started = nanoseconds();
#endif
    return true;
}

bool ordered_query_end(uint64_t mode) {
    (void)mode;
#ifdef MARK_QUERY_INSTRUCTIONS
    CALLGRIND_TOGGLE_COLLECT;
#else
    elapsed += nanoseconds() - started;
#endif
    return true;
}

uint64_t ordered_query_elapsed(void) {
    return elapsed;
}
