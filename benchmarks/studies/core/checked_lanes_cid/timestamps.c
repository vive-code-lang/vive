#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <time.h>
static uint64_t stamp(clockid_t clock) {
    struct timespec ts;
    clock_gettime(clock,&ts);
    return (uint64_t)ts.tv_sec*1000000000u+(uint64_t)ts.tv_nsec;
}
uint64_t wall_ns(void) { return stamp(CLOCK_MONOTONIC_RAW); }
uint64_t cpu_ns(void) { return stamp(CLOCK_PROCESS_CPUTIME_ID); }
