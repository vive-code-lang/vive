/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the actual checked export with its runtime allocator hooks. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t calls, fail_at, live, peak;

static void *acquired(void *p) {
    if (p && ++live > peak) peak = live;
    return p;
}
static void *test_malloc(size_t n) { return ++calls == fail_at ? NULL : acquired(malloc(n)); }
static void *test_calloc(size_t n, size_t size) { return ++calls == fail_at ? NULL : acquired(calloc(n, size)); }
static void *test_realloc(void *old, size_t n) {
    if (++calls == fail_at) return NULL;
    if (!old) return acquired(realloc(NULL, n));
    return realloc(old, n);
}
static void test_free(void *p) {
    if (p) {
        if (!live) abort();
        live--;
    }
    free(p);
}
#define VV_MALLOC test_malloc
#define VV_CALLOC test_calloc
#define VV_REALLOC test_realloc
#define VV_FREE test_free
#include "wav_info_encode.c"

static uint8_t *read_file(const char *path, size_t *length) {
    FILE *f = fopen(path, "rb");
    if (!f || fseek(f, 0, SEEK_END)) return NULL;
    long n = ftell(f);
    if (n < 0 || fseek(f, 0, SEEK_SET)) return NULL;
    uint8_t *p = malloc((size_t)n);
    if (!p || fread(p, 1, (size_t)n, f) != (size_t)n || fclose(f)) return NULL;
    *length = (size_t)n;
    return p;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    size_t n, expected_size;
    uint8_t *src = read_file(argv[1], &n), *expected = read_file(argv[2], &expected_size);
    uint8_t *dst = src ? malloc(n + 128) : NULL;
    if (!dst || !expected || n == 0) return 2;
    uint64_t written = 0;
    if (!vive_wav_info_encode(src, n, dst, n + 128, 1, 0, 50, &written) ||
        live || written != expected_size || memcmp(dst, expected, expected_size)) return 1;
    size_t allocations = calls, max_live = peak;
    for (fail_at = 1; fail_at <= allocations; fail_at++) {
        calls = 0;
        written = UINT64_MAX;
        if (vive_wav_info_encode(src, n, dst, n + 128, 1, 0, 50, &written) ||
            calls != fail_at || live || written != UINT64_MAX) return 1;
    }
    fail_at = 0;
    if (vive_wav_info_encode(src, n - 1, dst, n + 128, 1, 0, 50, &written) || live ||
        vive_wav_info_encode(src, n, dst, 12, 1, 0, 50, &written) || live || written != UINT64_MAX) return 1;
    printf("{\"allocation_refusals\":%zu,\"peak_live_allocations\":%zu,"
           "\"decode_and_output_refusals\":2,\"live_on_all_returns\":%zu,\"stock_list_bytes\":%zu}\n",
           allocations, max_live, live, expected_size);
    free(dst); free(expected); free(src);
    return 0;
}
