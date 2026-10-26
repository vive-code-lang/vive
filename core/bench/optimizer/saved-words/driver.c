#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern bool vive_saved_digest(const uint64_t *, size_t, uint64_t *);

static uint64_t now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint64_t next(uint64_t x) {
    return x * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    size_t payload = strtoull(argv[1], NULL, 10), count = strtoull(argv[2], NULL, 10);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    size_t calls = strtoull(argv[4], NULL, 10);
    uint64_t *input = malloc((payload + 1) * sizeof *input);
    uint64_t *results = malloc(calls * sizeof *results);
    bool *statuses = malloc(calls * sizeof *statuses);
    if (!input || !results || !statuses || !calls) return 3;
    input[0] = count;
    uint64_t state = seed, expected = 0;
    for (size_t i = 1; i <= payload; ++i) {
        input[i] = state = next(state);
        if (i <= count) expected = (33 * expected) ^ state;
    }
    const uint64_t sentinel = UINT64_C(0x5e8323a97046d1f8);
    for (size_t i = 0; i < calls; ++i) results[i] = sentinel;
    uint64_t start = now();
    for (size_t i = 0; i < calls; ++i)
        statuses[i] = vive_saved_digest(input, payload + 1, &results[i]);
    uint64_t elapsed = now() - start;
    bool valid = count <= payload;
    for (size_t i = 0; i < calls; ++i)
        if (statuses[i] != valid || results[i] != (valid ? expected : sentinel)) return 4;
    state = seed;
    if (input[0] != count) return 5;
    for (size_t i = 1; i <= payload; ++i)
        if (input[i] != (state = next(state))) return 5;
    printf("%d %" PRIu64 " %" PRIu64 "\n", statuses[0], results[0], elapsed);
    free(statuses);
    free(results);
    free(input);
    return 0;
}
