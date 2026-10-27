#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_entry(uint64_t, uint64_t *);

static uint64_t clock_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

static uint64_t input(unsigned i, unsigned mode) {
    uint64_t r = (UINT64_C(0x9e3779b97f4a7c15) * (i + 1));
    if (mode == 3) mode = i % 3;
    if (mode == 0) return i == 0 ? 0 : (r & 1023);
    if (mode == 1) return r;
    unsigned shift = 1 + i % 11;
    uint64_t base = (UINT64_C(1) << 52) | (r & ((UINT64_C(1) << 52) - 1));
    return (base << shift) + (UINT64_C(1) << (shift - 1)) + i % 3 - 1;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    unsigned mode = (unsigned)strtoul(argv[1], NULL, 10);
    unsigned calls = (unsigned)strtoul(argv[2], NULL, 10);
    uint64_t bank[256], digest = 0, out;
    for (unsigned i = 0; i < 256; ++i) bank[i] = input(i, mode);
    uint64_t start = clock_ns();
    for (unsigned i = 0; i < calls; ++i) {
        if (!vive_entry(bank[i % 256], &out)) return 1;
        digest += (out ^ i);
    }
    uint64_t elapsed = clock_ns() - start;
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, digest);
    return 0;
}
