#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_entry(const uint8_t *, size_t, uint8_t *, size_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return UINT64_C(1000000000) * t.tv_sec + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const unsigned mode = strtoul(argv[1], NULL, 10), calls = strtoul(argv[2], NULL, 10);
    uint8_t src[8192 + 32], dst[8192 + 32];
    for (size_t i = 0; i < sizeof(src); ++i) { src[i] = (37 * i + 11) & 255; dst[i] = 0xa5; }
    uint64_t digest = 0, out = UINT64_MAX;
    const uint64_t start = now();
    for (unsigned i = 0; i < calls; ++i) {
        unsigned bank = i & 15, shape = mode == 3 ? bank % 3 : mode;
        unsigned n = shape == 0 ? bank + 1 : shape == 1 ? 4096 + bank : 257 + bank;
        unsigned m = shape == 2 ? n - (bank % 9 + 1) : n;
        bool ok = vive_entry(src + (bank & 3), n, dst + (bank & 3), m, &out);
        if (ok != (m >= n)) return 1;
        digest += out + dst[(bank & 3) + m / 2] + ok;
    }
    const uint64_t elapsed = now() - start;
    printf("%" PRIu64 " %" PRIu64 "\n", elapsed, digest);
    return 0;
}
