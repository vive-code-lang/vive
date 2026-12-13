#define _POSIX_C_SOURCE 200809L
#include "runtime.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool collection(size_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    size_t n = strtoull(argv[1], NULL, 10), calls = strtoull(argv[2], NULL, 10);
    char *opts[] = {argv[0], "--allocation-fails"};
    if (!vv_rt_config(1 + atoi(argv[3]), opts)) return 2;
    uint64_t digest = UINT64_MAX, start = now();
    bool ok = false;
    for (size_t i = 0; i < calls; ++i) ok = collection(n, &digest);
    uint64_t elapsed = now() - start;
    printf("%d %" PRIu64 " %" PRIu64 "\n", ok, digest, elapsed);
}
