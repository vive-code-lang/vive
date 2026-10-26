#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool transform(uint64_t *, size_t, const uint64_t *, size_t, uint64_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint64_t input(size_t i, uint64_t seed) {
    return (i + seed) * UINT64_C(0xe334942bee981037);
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    size_t d = strtoull(argv[1], NULL, 10), s = strtoull(argv[2], NULL, 10);
    uint64_t n = strtoull(argv[3], NULL, 10), calls = strtoull(argv[4], NULL, 10), seed = strtoull(argv[5], NULL, 10);
    uint64_t *dst = d ? malloc(d * sizeof *dst) : NULL, *src = s ? malloc(s * sizeof *src) : NULL;
    const uint64_t fill = UINT64_C(0xdeadc0def10bce09);
    for (size_t i = 0; i < d; ++i) dst[i] = fill;
    for (size_t i = 0; i < s; ++i) src[i] = input(i, seed);
    uint64_t out[3];
    bool ok = transform(dst, d, src, s, n, out);
    uint64_t start = now();
    for (uint64_t i = 0; i < calls; ++i) ok = transform(dst, d, src, s, n, out);
    uint64_t elapsed = now() - start;
    size_t stop = n < d ? n : d;
    if (s < stop) stop = s;
    uint64_t why = stop == n ? 0 : stop == s ? 1 : 2;
    uint64_t last = why == 2 ? 3 * src[stop] + 7 : stop ? 3 * src[stop - 1] + 7 : 0;
    if (ok != (why == 0) || out[0] != stop || out[1] != why || out[2] != last) return 1;
    for (size_t i = 0; i < s; ++i) if (src[i] != input(i, seed)) return 1;
    for (size_t i = 0; i < d; ++i) if (dst[i] != (i < stop ? 3 * src[i] + 7 : fill)) return 1;
    printf("%" PRIu64 "\n", elapsed);
    free(src);
    free(dst);
}
