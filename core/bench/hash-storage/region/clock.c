#define _POSIX_C_SOURCE 200809L
#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>

static uint64_t begin, total, intervals;

bool hash_bench_mark(uint64_t edge) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now)) abort();
    uint64_t ns = (uint64_t)now.tv_sec * UINT64_C(1000000000) + now.tv_nsec;
    if (edge) {
        assert(!begin);
        begin = ns;
    } else {
        assert(begin);
        total += ns - begin;
        ++intervals;
        begin = 0;
    }
    return true;
}

static void record(void) {
    const char *dir = getenv("VIVE_CLEAR_INTERVALS");
    if (!dir) return;
    char path[4096];
    int n = snprintf(path, sizeof path, "%s/%ld.tsv", dir, (long)getpid());
    assert(!begin && n > 0 && (size_t)n < sizeof path);
    FILE *file = fopen(path, "wx");
    assert(file);
    fprintf(file, "%" PRIu64 "\t%" PRIu64 "\n", intervals, total);
    assert(!fclose(file));
}

bool register_clock(uint64_t n, uint64_t mode) {
    (void)n;
    (void)mode;
    return atexit(record) == 0;
}
