/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Compile the selected row implementation separately. Link exactly one into this driver. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

bool vive_hflip_row(const uint8_t *, size_t, uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);

enum { Guard = 32, Fill = 0xa6 };

static void fail(const char *message)
{
    fprintf(stderr, "%s\n", message);
    exit(1);
}

static uint64_t number(const char *s)
{
    char *end;
    errno = 0;
    uint64_t n = strtoull(s, &end, 10);
    if (*s < '0' || *s > '9' || *end || errno || !n)
        fail("Expected a positive integer.");
    return n;
}

static uint64_t now_ns(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) fail("Reading the monotonic clock failed.");
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + ts.tv_nsec;
}

static uint8_t pixel_byte(size_t pixel, size_t channel)
{
    return (29 * pixel + 71 * (pixel >> 5) + 113 * (pixel >> 10)) ^ (137 * channel + (pixel >> 2));
}

static void check_row(const uint8_t *row, size_t pixels, size_t unit, bool flipped)
{
    size_t bytes = pixels * unit;
    for (size_t i = 0; i < Guard; ++i)
        if (row[-Guard + (ptrdiff_t)i] != Fill || row[bytes+i] != Fill)
            fail("Row canary was overwritten.");
    for (size_t x = 0; x < pixels; ++x)
        for (size_t c = 0; c < unit; ++c)
            if (row[x*unit+c] != pixel_byte(flipped ? pixels - 1 - x : x, c))
                fail("Row differs from the pixel-reversal oracle.");
}

static void flip(const uint8_t *src, uint8_t *dst, size_t bytes, size_t pixels, size_t unit)
{
    uint64_t written = UINT64_MAX;
    if (!vive_hflip_row(src, bytes, dst, bytes, pixels, unit, &written) || written != bytes)
        fail("Row implementation refused the input or returned the wrong length.");
}

static void exercise(size_t pixels, size_t unit, uint64_t iterations, bool measure)
{
    if ((unit != 1 && unit != 3) || pixels > (SIZE_MAX - 2*Guard) / unit)
        fail("Expected a representable row of one- or three-byte pixels.");
    size_t bytes = pixels * unit;
    uint8_t *a = malloc(bytes + 2*Guard), *b = malloc(bytes + 2*Guard);
    if (!a || !b) fail("Could not allocate row buffers.");
    memset(a, Fill, bytes + 2*Guard);
    memset(b, Fill, bytes + 2*Guard);
    uint8_t *src = a + Guard, *dst = b + Guard;
    for (size_t x = 0; x < pixels; ++x)
        for (size_t c = 0; c < unit; ++c)
            src[x*unit+c] = pixel_byte(x, c);
    flip(src, dst, bytes, pixels, unit);
    check_row(src, pixels, unit, false);
    check_row(dst, pixels, unit, true);

    /* Each output supplies the next input. The timed loop uses the same
     * external ABI and length check for either implementation. */
    uint64_t start = measure ? now_ns() : 0;
    for (uint64_t i = 0; i < iterations; ++i) {
        flip(src, dst, bytes, pixels, unit);
        uint8_t *previous = src;
        src = dst;
        dst = previous;
    }
    uint64_t elapsed = measure ? now_ns() - start : 0;
    check_row(src, pixels, unit, iterations & 1);
    check_row(dst, pixels, unit, !(iterations & 1));
    if (measure) {
        uint32_t sample = (uint32_t)src[0] << 24 | (uint32_t)src[bytes/3] << 16 |
                          (uint32_t)src[bytes/2] << 8 | src[bytes-1];
        printf("{\"pixels\":%zu,\"unit\":%zu,\"iterations\":%" PRIu64
               ",\"elapsed_ns\":%" PRIu64 ",\"sample\":%" PRIu32 "}\n",
               pixels, unit, iterations, elapsed, sample);
    }
    free(a);
    free(b);
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--verify")) {
        const size_t widths[] = {32, 383, 384, 3192};
        for (size_t i = 0; i < sizeof(widths)/sizeof(*widths); ++i)
            for (size_t unit = 1; unit <= 3; unit += 2)
                exercise(widths[i], unit, 2, false);
        puts("{\"verified_shapes\":8}");
        return 0;
    }
    if (argc == 5 && !strcmp(argv[1], "--time")) {
        exercise(number(argv[2]), number(argv[3]), number(argv[4]), true);
        return 0;
    }
    fprintf(stderr, "Usage: %s --verify | --time PIXELS UNIT ITERATIONS\n", argv[0]);
    return 2;
}
