/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test link only. Call the real checked code unless an error edge is requested. */
#include "png_vive.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

bool png_real_row(const uint8_t *, size_t, const uint8_t *, size_t,
                  uint8_t *, size_t, uint64_t, uint64_t, uint64_t *);
bool png_real_inplace(const uint8_t *, size_t, uint8_t *, size_t,
                      uint64_t, uint64_t, uint64_t *);

static int probe(const char *path, uint64_t kind, uint64_t bpp, size_t input, size_t prior, uint64_t *out)
{
    const char *mode = getenv("VIVE_PNG_PROBE");
    if (getenv("VIVE_PNG_TRACE"))
        fprintf(stderr, "VIVE-PNG-ROW %s %u %u %zu %zu\n", path, (unsigned)kind, (unsigned)bpp, input, prior);
    if (mode && !strncmp(mode, path, strlen(path)) && mode[strlen(path)] == '-') {
        fprintf(stderr, "VIVE-PNG-PROBE %s\n", mode);
        if (!strcmp(mode + strlen(path) + 1, "short")) {
            *out = input - 1;
            return 1;
        }
        return 0;
    }
    return -1;
}

bool vive_png_unfilter(const uint8_t *src, size_t n, const uint8_t *prev, size_t prior,
                       uint8_t *dst, size_t cap, uint64_t kind, uint64_t bpp, uint64_t *out)
{
    int result = probe("row", kind, bpp, n, prior, out);
    return result < 0 ? png_real_row(src, n, prev, prior, dst, cap, kind, bpp, out) : (bool)result;
}

bool vive_png_unfilter_inplace(const uint8_t *src, size_t n, uint8_t *row, size_t cap,
                               uint64_t kind, uint64_t bpp, uint64_t *out)
{
    int result = probe("adam7", kind, bpp, n, n, out);
    return result < 0 ? png_real_inplace(src, n, row, cap, kind, bpp, out) : (bool)result;
}
