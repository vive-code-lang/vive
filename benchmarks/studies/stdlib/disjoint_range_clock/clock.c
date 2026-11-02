#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <time.h>
static uint64_t started;
uint64_t total_ns;
static uint64_t now(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
bool rotation_meter(uint64_t active) {
    #ifdef RANGE_CONTROL
    if (!active) ++total_ns;
#else
    if (active) started = now();
    else total_ns += now() - started;
#endif
    return true;
}
bool range_clock_shift(uint64_t i, uint64_t *offset) {
    *offset = i & 1;
    return true;
}
