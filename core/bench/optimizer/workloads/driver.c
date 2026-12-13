#define _POSIX_C_SOURCE 200809L
#include "runtime.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool bench_walk(bool, uint64_t *, uint64_t *);
extern bool vive_prefix(const uint64_t *, size_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint64_t next(uint64_t x) {
    return x * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
}

/* kind, words including header, count in header, seed, calls, refuse allocation */
int main(int argc, char **argv) {
    if (argc != 7) return 2;
    const bool is_walk = !strcmp(argv[1], "walk");
    const size_t len = strtoull(argv[2], NULL, 10);
    const uint64_t count = strtoull(argv[3], NULL, 10), seed = strtoull(argv[4], NULL, 10);
    const size_t calls = strtoull(argv[5], NULL, 10);
    char *opts[] = {argv[0], "--allocation-fails"};
    if (!vv_rt_config(1 + atoi(argv[6]), opts)) return 2;
    uint64_t *input = len ? malloc(len * sizeof *input) : NULL;
    if (len) input[0] = count;
    uint64_t state = seed;
    for (size_t i = 1; i < len; ++i) input[i] = state = next(state);

    uint64_t a = UINT64_MAX, b = UINT64_MAX;
    bool ok = false;
    uint64_t start = now();
    if (is_walk) {
        for (size_t i = 0; i < calls; ++i) ok = bench_walk(count != 0, &a, &b);
    } else {
        for (size_t i = 0; i < calls; ++i) ok = vive_prefix(input, len, &b);
    }
    uint64_t elapsed = now() - start;
    state = seed;
    if (len && input[0] != count) return 3;
    for (size_t i = 1; i < len; ++i) {
        state = next(state);
        if (input[i] != state) return 3;
    }
    free(input);
    printf("%d %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", ok, a, b, elapsed);
}
