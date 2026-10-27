#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef bool (*swap_fn)(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool rust_swap(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool cpp_swap(uint8_t *, size_t, uint64_t, uint64_t *);
extern bool vive_swap_adjacent(uint8_t *, size_t, uint64_t, uint64_t *);

static uint64_t ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC_RAW, &t);
    return (uint64_t)t.tv_sec*1000000000 + (uint64_t)t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    unsigned width = (unsigned)strtoul(argv[2], NULL, 10);
    unsigned runs = (unsigned)strtoul(argv[3], NULL, 10);
    static _Alignas(64) uint8_t data[8192];
    if (!width || width > sizeof data/2) return 2;
    swap_fn f = !strcmp(argv[1], "rust") ? rust_swap : !strcmp(argv[1], "cpp") ? cpp_swap : vive_swap_adjacent;
    for (unsigned i = 0; i < 2*width; ++i) data[i] = (uint8_t)(i*31+i/3);
    uint64_t changed = 0, sum = 0;
    uint64_t t = ns();
    for (unsigned i = 0; i < runs; ++i) {
        if (!f(data, 2*width, width, &changed) || changed != width) return 1;
        sum += data[0];
    }
    printf("%"PRIu64" %"PRIu64"\n", ns()-t, sum);
}
