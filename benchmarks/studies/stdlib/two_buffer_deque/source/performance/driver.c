#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool KERNEL(uint64_t, uint64_t, uint64_t *);
static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    uint64_t n = strtoull(argv[1], 0, 10), mode = strtoull(argv[2], 0, 10);
    uint64_t repeats = strtoull(argv[3], 0, 10), sum = 0;
    if (!repeats || mode > 5) return 2;
    uint64_t start = now();
    for (uint64_t i = 0; i < repeats; ++i) {
        uint64_t result = 0;
        if (!KERNEL(n, mode, &result)) return 1;
        sum += result;
    }
    printf("%" PRIu64 " %" PRIu64 "\n", sum, now() - start);
}
