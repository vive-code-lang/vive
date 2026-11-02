#define _GNU_SOURCE
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t wall_start, cpu_start, total_wall, total_cpu;
static uint64_t *expected, remaining;
static unsigned starts, stops;
static bool matched;

static uint64_t now(clockid_t clock) {
    struct timespec stamp;
    if (clock_gettime(clock, &stamp)) abort();
    return stamp.tv_sec * UINT64_C(1000000000) + stamp.tv_nsec;
}

void rank_clock_start(void) {
    ++starts;
    cpu_start = now(CLOCK_THREAD_CPUTIME_ID);
    wall_start = now(CLOCK_MONOTONIC_RAW);
}
void rank_clock_stop(void) {
    total_wall += now(CLOCK_MONOTONIC_RAW) - wall_start;
    total_cpu += now(CLOCK_THREAD_CPUTIME_ID) - cpu_start;
    ++stops;
}

bool sort_owner_phase(uint64_t point) {
    if (point == 1) rank_clock_start(); else rank_clock_stop();
    return true;
}
bool natural_read_id(uint64_t id) {
    if (!remaining || expected[--remaining] != id) matched = false;
    return true;
}
extern bool SUBJECT(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t *);
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    FILE *input = fopen(argv[1], "r"), *frame = fopen(argv[2], "r");
    if (!input || !frame) return 3;
    uint64_t args[6], result, digest;
    for (size_t i = 0; i != 6; ++i) if (fscanf(input, "%" SCNu64, args+i) != 1) return 4;
    uint64_t n = args[0], repeats = strtoull(argv[3], NULL, 10);
    expected = calloc(n, sizeof(*expected));
    if (!expected || fscanf(frame, "%" SCNu64, &digest) != 1) return 5;
    for (size_t i = 0; i != n; ++i) if (fscanf(frame, "%" SCNu64, expected+i) != 1) return 6;
    fclose(input); fclose(frame);
    for (uint64_t i = 0; i != repeats; ++i) {
        remaining = n; matched = true; starts = stops = 0;
        if (!SUBJECT(args[0],args[1],args[2],args[3],args[4],args[5],&result)
            || result != digest || remaining || !matched || starts != 1 || stops != 1) return 7;
    }
    printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", repeats, n * 8, total_wall, total_cpu);
    free(expected);
    return 0;
}
