#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_map_cost(uint64_t n, uint64_t mode, uint64_t sparse, uint64_t *out);
static uint64_t start, elapsed, calls;

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}
void map_clock_begin(void) { start = now(); }
void map_clock_end(void) { elapsed += now() - start; ++calls; }

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    uint64_t sparse = strtoull(argv[1], NULL, 10), repeats = strtoull(argv[2], NULL, 10);
    uint64_t sum = 0;
    for (uint64_t i = 0; i < repeats; ++i) {
        uint64_t value;
        if (!vive_map_cost(65536, 0, sparse, &value)) return 1;
        sum += value;
    }
    if (calls != repeats) return 1;
    printf("%" PRIu64 " %" PRIu64 "\n", sum, elapsed);
    return 0;
}
