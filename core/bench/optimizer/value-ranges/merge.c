#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

struct record { uint64_t key; uint64_t *data; size_t len; };
extern bool merge(void *, size_t, uint64_t *, size_t, uint64_t *, size_t,
                  uint64_t, uint64_t, uint64_t);

static uint64_t now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static bool expected(const struct record *records, size_t vector_len,
                     const uint64_t *src, size_t src_len, uint64_t *dst, size_t dst_len,
                     size_t first, size_t middle, size_t stop) {
    size_t left = first, right = middle, out = first;
    while (left < middle || right < stop) {
        bool take_left = left < middle;
        if (take_left && right < stop) {
            if (left >= src_len || right >= src_len || src[left] >= vector_len || src[right] >= vector_len)
                return false;
            take_left = records[src[left]].key <= records[src[right]].key;
        }
        size_t index = take_left ? left++ : right++;
        if (index >= src_len || out >= dst_len) return false;
        dst[out++] = src[index];
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    size_t n = strtoull(argv[1], NULL, 10), mode = strtoull(argv[2], NULL, 10);
    uint64_t calls = strtoull(argv[3], NULL, 10);
    size_t middle = mode == 2 ? n + 1 : n / 2, stop = mode == 2 ? n + 3 : n;
    size_t ns = n - (mode == 1), nd = mode == 3 ? n / 2 : n, nv = n - (mode == 4);
    struct record *records = calloc(nv, sizeof(*records));
    uint64_t *src = malloc(ns * sizeof(*src)), *dst = malloc(nd * sizeof(*dst)), *want = malloc(nd * sizeof(*want));
    if (!records || !src || !dst || !want) return 3;
    for (size_t i = 0; i < nv; ++i)
        records[i].key = i < middle ? 2 * i : 2 * (i - middle) + 1;
    for (size_t i = 0; i < ns; ++i) src[i] = i;
    for (size_t i = 0; i < nd; ++i) dst[i] = want[i] = UINT64_MAX;
    bool ok = expected(records, nv, src, ns, want, nd, 0, middle, stop);
    uint64_t successes = 0, start = now();
    for (uint64_t k = 0; k < calls; ++k)
        successes += merge(records, nv, src, ns, dst, nd, 0, middle, stop);
    uint64_t elapsed = now() - start;
    if (successes != (ok ? calls : 0)) return 4;
    for (size_t i = 0; i < nd; ++i)
        if (dst[i] != want[i]) return 5;
    printf("%" PRIu64 "\n", elapsed);
    free(records);
    free(src);
    free(dst);
    free(want);
}
