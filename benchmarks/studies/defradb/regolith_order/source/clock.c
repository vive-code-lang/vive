#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

static struct timespec start;

void key_start(void) {
    clock_gettime(CLOCK_MONOTONIC, &start);
}

void key_stop(void) {
    struct timespec end;
    clock_gettime(CLOCK_MONOTONIC, &end);
    int64_t ns = (end.tv_sec - start.tv_sec) * INT64_C(1000000000) + end.tv_nsec - start.tv_nsec;
    fprintf(stderr, "clock_ns %" PRId64 "\n", ns);
}
