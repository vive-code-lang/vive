#define _POSIX_C_SOURCE 200809L
#undef NDEBUG
#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef CLOCK_MONOTONIC_RAW
#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC
#endif

typedef bool renderer(const uint8_t *, size_t, uint8_t *, size_t, uint8_t *, size_t,
                      uint8_t *, size_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
extern renderer vive_png_base, vive_png_limit, vive_png_offset, vive_png_window;
static renderer *const renderers[] = {vive_png_base, vive_png_limit, vive_png_offset, vive_png_window};
static const char *const names[] = {"base", "limit", "offset", "window"};

static uint64_t nanos(void) {
    struct timespec t;
    assert(clock_gettime(CLOCK_MONOTONIC_RAW, &t) == 0);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static uint8_t *read_fixture(const char *name, size_t *size) {
    FILE *file = fopen(name, "rb");
    assert(file);
    fseek(file, 0, SEEK_END);
    *size = (size_t)ftell(file);
    rewind(file);
    uint8_t *bytes = malloc(*size + 2);
    assert(fread(bytes + 1, 1, *size, file) == *size);
    fclose(file);
    return bytes;
}

static void measure(unsigned w, unsigned h, unsigned ch, unsigned adam, bool check_only) {
    char path[64];
    size_t src_size, out_size;
    snprintf(path, sizeof(path), "%ux%u-%u-%u.raw", w, h, ch, adam);
    uint8_t *src = read_fixture(path, &src_size);
    snprintf(path, sizeof(path), "%ux%u-%u-%u.rgba", w, h, ch, adam);
    uint8_t *expected = read_fixture(path, &out_size);
    size_t row_size = (size_t)w * ch;
    uint8_t *row = malloc(row_size + 2), *residual = malloc(row_size + 2), *out = malloc(out_size + 2);
    memset(row, 0x9a, row_size + 2);
    memset(residual, 0xb2, row_size + 2);
    memset(out, 0xcc, out_size + 2);
    uint64_t written = 0;

    for (unsigned i = 0; i < 4; ++i) {
        assert(renderers[i](src+1, src_size, residual+1, row_size, row+1, row_size, out+1, out_size,
                            w, h, ch, adam, UINT64_MAX, &written));
        assert(written == out_size && memcmp(out+1, expected+1, out_size) == 0);
        assert(row[0] == 0x9a && row[row_size+1] == 0x9a);
        assert(residual[0] == 0xb2 && residual[row_size+1] == 0xb2);
        assert(out[0] == 0xcc && out[out_size+1] == 0xcc);
        written = 0xfedc;
        assert(!renderers[i](src+1, src_size-1, residual+1, row_size, row+1, row_size, out+1, out_size,
                             w, h, ch, adam, UINT64_MAX, &written) && written == 0xfedc);
    }

    if (!check_only) {
        unsigned reps = w == 512 ? 3 : 64;
        for (unsigned block = 0; block < 24; ++block) {
            for (unsigned j = 0; j < 4; ++j) {
                unsigned i = ((block % 2 ? 3-j : j) + (block/2) % 4) % 4;
                uint64_t start = nanos();
                for (unsigned t = 0; t < reps; ++t) {
                    assert(renderers[i](src+1, src_size, residual+1, row_size, row+1, row_size, out+1, out_size,
                                        w, h, ch, adam, UINT64_MAX, &written));
                }
                uint64_t delta = nanos() - start;
                printf("%u\t%u\t%u\t%u\t%u\t%s\t%u\t%llu\n", w, h, ch, adam, block, names[i], reps,
                       (unsigned long long)delta);
            }
        }
    }
    free(out);
    free(residual);
    free(row);
    free(expected);
    free(src);
}

int main(int argc, char **argv) {
    const unsigned dims[][2] = {{1,9}, {8,1}, {3,2}, {64,48}, {512,384}};
    (void)argv;
    for (size_t j = 0; j < sizeof(dims) / sizeof(*dims); ++j)
        for (unsigned ch = 3; ch <= 4; ++ch)
            for (unsigned adam = 0; adam <= 1; ++adam)
                measure(dims[j][0], dims[j][1], ch, adam, argc > 1 || j < 3);
    if (argc > 1)
        puts("All 20 PNG raster shapes matched their expected pixels, bounds and truncated-input behavior.");
}
