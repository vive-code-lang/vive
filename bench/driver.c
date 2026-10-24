#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void colang_affine(uint32_t *, size_t, uint32_t, uint32_t);
void colang_axpy(uint32_t *, const uint32_t *, size_t, uint32_t);

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000 + (uint64_t)ts.tv_nsec;
}

static uint32_t init_x(size_t i) { return (uint32_t)i * 2654435761u + 1234567u; }
static uint32_t init_y(size_t i) { return ~((uint32_t)i * 17u); }

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const int axpy = strcmp(argv[1], "axpy") == 0;
    const size_t n = strtoull(argv[2], NULL, 10);
    const size_t passes = strtoull(argv[3], NULL, 10);
    const uint32_t mul = 1664525u, add = 1013904223u;
    // One extra element keeps the zero-length slice non-null and checks the upper bound.
    uint32_t *x = malloc((n + 1) * sizeof(*x));
    uint32_t *y = axpy ? malloc((n + 1) * sizeof(*y)) : NULL;
    for (size_t i = 0; i <= n; ++i) {
        x[i] = init_x(i);
        if (axpy) y[i] = init_y(i);
    }

    uint64_t elapsed;
    if (axpy) {
        colang_axpy(y, x, n, mul);
        const uint64_t begin = now_ns();
        for (size_t p = 0; p < passes; ++p) colang_axpy(y, x, n, mul);
        elapsed = now_ns() - begin;
    } else {
        colang_affine(x, n, mul, add);
        const uint64_t begin = now_ns();
        for (size_t p = 0; p < passes; ++p) colang_affine(x, n, mul, add);
        elapsed = now_ns() - begin;
    }

    // Compose the scalar affine recurrence, then check every element once.
    uint32_t scale = 1, bias = 0;
    for (size_t p = 0; p < passes + 1; ++p) {
        scale *= mul;
        bias = bias * mul + add;
    }
    for (size_t i = 0; i <= n; ++i) {
        uint32_t want_x = init_x(i);
        uint32_t want_y = init_y(i);
        if (i < n) {
            if (axpy) want_y += (uint32_t)(passes + 1) * mul * want_x;
            else want_x = want_x * scale + bias;
        }
        if (x[i] != want_x || (axpy && y[i] != want_y)) {
            fprintf(stderr, "%s differs at element %zu of %zu\n", argv[1], i, n);
            return 1;
        }
    }
    free(y);
    free(x);
    printf("%" PRIu64 "\n", elapsed);
    return 0;
}
