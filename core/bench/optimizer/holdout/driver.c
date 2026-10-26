#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef HOLDOUT_FN
#define HOLDOUT_FN compact
#endif
extern bool HOLDOUT_FN(const uint64_t *, size_t, uint64_t *);

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + t.tv_nsec;
}

/* SplitMix64's finalizer permutes 64-bit words, so every new run has a distinct value. */
static uint64_t mix(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static size_t generate(uint64_t *words, size_t n, uint64_t seed, size_t span) {
    size_t runs = 0;
    words[0] = n;
    for (size_t i = 0; i < n; ++runs) {
        seed += UINT64_C(0x9e3779b97f4a7c15);
        uint64_t value = mix(seed);
        size_t length = 1 + mix(seed ^ UINT64_C(0xd1b54a32d192ed03)) % span;
        if (length > n - i) length = n - i;
        for (size_t j = 0; j < length; ++j) words[++i] = value;
    }
    return runs;
}

struct result {
    uint64_t digest;
    bool ok;
};

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: run <shape> <n> <seed> <calls> | run --dump <shape> <n> <seed>\n");
        return 2;
    }
    bool dump = strcmp(argv[1], "--dump") == 0;
    const char *shape = argv[1 + dump];
    size_t span;
    if (strcmp(shape, "unique") == 0) span = 1;
    else if (strcmp(shape, "mixed") == 0) span = 7;
    else if (strcmp(shape, "long") == 0) span = 127;
    else return 2;
    size_t n = strtoull(argv[2 + dump], NULL, 10);
    uint64_t seed = strtoull(argv[3 + dump], NULL, 10);
    if (n >= SIZE_MAX / sizeof(uint64_t)) return 2;
    size_t bytes = (n + 1) * sizeof(uint64_t);
    uint64_t *words = malloc(bytes);
    if (!words) return 2;
    size_t runs = generate(words, n, seed, span);
    if (dump) {
        for (size_t i = 0; i <= n; ++i) printf("%" PRIu64 "\n", words[i]);
        free(words);
        return 0;
    }

    size_t calls = strtoull(argv[4], NULL, 10);
    uint64_t *original = malloc(bytes);
    struct result *results = calloc(calls, sizeof *results);
    if (!calls || !original || !results) return 2;
    memcpy(original, words, bytes);
    for (size_t i = 0; i < calls; ++i) results[i].digest = UINT64_C(0x5e8323a97046d1f8);

    uint64_t start = now_ns();
    for (size_t i = 0; i < calls; ++i)
        results[i].ok = HOLDOUT_FN(words, n + 1, &results[i].digest);
    uint64_t elapsed = now_ns() - start;

    if (memcmp(words, original, bytes) != 0) return 3;
    for (size_t i = 1; i < calls; ++i)
        if (results[i].ok != results[0].ok || results[i].digest != results[0].digest) return 4;
    printf("%d %" PRIu64 " %" PRIu64 " %zu\n", results[0].ok, results[0].digest, elapsed, runs);
    free(results);
    free(original);
    free(words);
    return 0;
}
