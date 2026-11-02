#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>

// The benchmark driver invokes one history at a time in each loaded library.
static uint64_t started, elapsed, intervals;

bool hash_bench_mark(uint64_t edge) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time)) abort();
    uint64_t now = (uint64_t)time.tv_sec * UINT64_C(1000000000) + (uint64_t)time.tv_nsec;
    if (edge) started = now;
    else { elapsed += now - started; ++intervals; }
    return true;
}

void hash_bench_reset(void) { elapsed = 0; intervals = 0; }
uint64_t hash_bench_read(uint64_t *count) { *count = intervals; return elapsed; }
