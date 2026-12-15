/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#define _POSIX_C_SOURCE 200809L
#include "vive_normalized_columns.h"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __typeof__(vive_normalized_columns) *Columns;

static float source[65536 * 8];
static float destination[65536];

static uint64_t cpu_ns(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void call(Columns fn, size_t width, size_t rows) {
    size_t bytes = width * sizeof(float);
    if (!fn((const uint8_t *)source, rows * bytes, (uint8_t *)destination,
            bytes, 0, bytes, rows).ok) abort();
}

static double sample(Columns fn, size_t width, size_t rows) {
    size_t cells = width * rows;
    size_t calls = (1u << 28) / cells;
    memset(destination, 0, width * sizeof(float));
    call(fn, width, rows);
    for (size_t col = 0; col < width; ++col)
        if (destination[col] != 4.0f * rows) abort();
    uint64_t start = cpu_ns();
    for (size_t i = 0; i < calls; ++i) call(fn, width, rows);
    return (double)(cpu_ns() - start) / (cells * calls);
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s before.so after.so\n", argv[0]);
        return 1;
    }
    Columns fn[2];
    for (int side = 0; side < 2; ++side) {
        void *lib = dlopen(argv[side + 1], RTLD_NOW | RTLD_LOCAL);
        if (!lib || !(fn[side] = dlsym(lib, "vive_normalized_columns"))) {
            fprintf(stderr, "%s\n", dlerror());
            return 1;
        }
    }
    for (size_t i = 0; i < sizeof(source) / sizeof(*source); ++i) source[i] = 4.0f;
    const size_t shapes[][2] = {{1024, 1}, {1024, 8}, {65536, 1}, {65536, 8}};
    puts("columns\trows\tpair\tbefore_cpu_ns_per_input\tafter_cpu_ns_per_input");
    for (size_t s = 0; s < sizeof(shapes) / sizeof(*shapes); ++s) {
        size_t width = shapes[s][0], rows = shapes[s][1];
        for (int pair = 0; pair < 10; ++pair) {
            double cost[2];
            int first = pair % 2;
            cost[first] = sample(fn[first], width, rows);
            cost[1 - first] = sample(fn[1 - first], width, rows);
            printf("%zu\t%zu\t%d\t%.6f\t%.6f\n", width, rows, pair, cost[0], cost[1]);
        }
    }
    return 0;
}
