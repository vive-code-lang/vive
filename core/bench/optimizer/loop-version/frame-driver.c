#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_transform_frame(const uint64_t *, size_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

static uint64_t input(uint64_t i, uint64_t seed) {
    return (i + seed) * UINT64_C(0xe334942bee981037);
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    size_t d = strtoull(argv[1], NULL, 10), s = strtoull(argv[2], NULL, 10);
    uint64_t n = strtoull(argv[3], NULL, 10), calls = strtoull(argv[4], NULL, 10), seed = strtoull(argv[5], NULL, 10);
    uint64_t *frame = malloc((s + 3) * sizeof *frame);
    frame[0] = n; frame[1] = s; frame[2] = d;
    for (size_t i = 0; i < s; ++i) frame[i + 3] = input(i, seed);
    uint64_t out = 0;
    bool ok = vive_transform_frame(frame, s + 3, &out);
    uint64_t start = now();
    for (uint64_t i = 0; i < calls; ++i) ok = vive_transform_frame(frame, s + 3, &out);
    uint64_t elapsed = now() - start;
    size_t stop = n < d ? n : d;
    if (s < stop) stop = s;
    uint64_t reason = stop == n ? 0 : stop == s ? 1 : 2;
    uint64_t last = reason == 2 ? input(stop, seed) * 3 + 7 : stop ? input(stop - 1, seed) * 3 + 7 : 0;
    uint64_t digest = (reason * 1000003 + stop) * 33 ^ last;
    for (size_t i = 0; i < stop; ++i) digest = digest * 33 ^ (input(i, seed) * 3 + 7);
    if (!ok || digest != out || frame[0] != n || frame[1] != s || frame[2] != d) return 1;
    for (size_t i = 0; i < s; ++i) if (frame[i + 3] != input(i, seed)) return 1;
    printf("%" PRIu64 "\n", elapsed);
    free(frame);
}
