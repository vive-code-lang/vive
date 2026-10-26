#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool split(const uint64_t *, size_t, uint64_t *, size_t, uint64_t *, size_t, uint64_t);

static uint64_t now(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) abort();
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    size_t n = strtoull(argv[1], NULL, 10), mode = strtoull(argv[2], NULL, 10);
    uint64_t stop = strtoull(argv[3], NULL, 10), calls = strtoull(argv[4], NULL, 10);
    size_t ns = mode == 2 ? n / 2 : n, nt = mode == 3 ? n / 2 : n, nv = mode == 4 ? n / 2 : n;
    uint64_t *src = malloc((ns ? ns : 1) * sizeof(*src));
    uint64_t *tags = malloc((nt ? nt : 1) * sizeof(*tags));
    uint64_t *values = malloc((nv ? nv : 1) * sizeof(*values));
    if (!src || !tags || !values) return 3;
    for (size_t i = 0; i < ns; ++i) src[i] = (i * UINT64_C(1315423911)) ^ (i >> 3);
    for (size_t i = 0; i < nt; ++i) tags[i] = UINT64_MAX;
    for (size_t i = 0; i < nv; ++i) values[i] = UINT64_MAX;
    uint64_t successes = 0, start = now();
    for (uint64_t i = 0; i < calls; ++i) successes += split(src, ns, tags, nt, values, nv, stop);
    uint64_t elapsed = now() - start;
    if (successes != (stop <= ns && stop <= nt && stop <= nv ? calls : 0)) return 4;
    for (size_t i = 0; i < nt; ++i) {
        bool written = i < stop && i < ns && i <= nv;
        if (tags[i] != (written ? src[i] >> 8 : UINT64_MAX)) return 5;
    }
    for (size_t i = 0; i < nv; ++i) {
        bool written = i < stop && i < ns && i < nt;
        if (values[i] != (written ? src[i] & 255 : UINT64_MAX)) return 6;
    }
    free(src);
    free(tags);
    free(values);
    printf("%" PRIu64 "\n", elapsed);
}
