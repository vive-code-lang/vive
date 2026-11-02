#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_drain(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t,
                       uint64_t, uint64_t, uint64_t *);
static uint64_t began, elapsed, markers;

static uint64_t now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

void xatu_drain_clock_start(void) { began = now(); }
void xatu_drain_clock_stop(void) { elapsed += now() - began; markers++; }

int main(int argc, char **argv)
{
    if (argc != 4) return 2;
    uint64_t n = strtoull(argv[1], NULL, 10);
    unsigned mode = strtoul(argv[2], NULL, 10);
    uint64_t calls = strtoull(argv[3], NULL, 10);
    struct range { uint64_t lo, hi, style, limit; } ranges[] = {
        {0, n / 4, 0, 0}, {n / 8, 3 * n / 8, 0, 0},
        {n / 4, 3 * n / 4, 2, n / 8}, {0, n, 0, n}
    };
    if (mode >= sizeof(ranges) / sizeof(*ranges)) return 2;
    struct range r = ranges[mode];
    uint64_t sum = 0;
    for (uint64_t i = 0; i < calls; i++) {
        uint64_t digest;
        if (!vive_drain(n, n, n / 3, r.lo, r.hi, r.style, r.limit, &digest)) return 1;
        sum += digest;
    }
    if (markers != calls) return 1;
    printf("%" PRIu64 " %" PRIu64 "\n", sum, elapsed);
    return 0;
}
