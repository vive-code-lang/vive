/* Test-only link interposer. Save both sides of each real checked decoder call
 * for offline replay against the pinned, unmodified C transform. */
#include "h264_idct.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

ViveH264IDCT vive_traced_h264_idct_add, vive_traced_h264_idct_dc_add;
ViveH264Block vive_traced_h264_idct_block;

static void snapshot(uint8_t *record, uint8_t *pixels, size_t n, int stride, uint8_t *coeff)
{
    uint8_t *base = stride < 0 ? pixels + n - 4 : pixels;
    for (int y = 0; y < 4; ++y)
        memcpy(record + 4 * y, base + (ptrdiff_t)y * stride, 4);
    memcpy(record + 16, coeff, 32);
}

static bool capture(int mode, uint8_t *p, size_t n, uint8_t *b, size_t m,
                    uint64_t stride, uint64_t *written)
{
    const int dc = mode == 1 || mode == 5;
    uint8_t record[101] = { dc };
    for (int i = 0; i < 4; ++i)
        record[1 + i] = stride >> (8 * i);
    snapshot(record + 5, p, n, (int)stride, b);
    bool ok = mode >= 3 ? vive_traced_h264_idct_block(p, n, b, m, stride, 8, 4, mode, written)
                        : (dc ? vive_traced_h264_idct_dc_add : vive_traced_h264_idct_add)
                          (p, n, b, m, stride, written);
    if (!ok)
        return false;
    snapshot(record + 53, p, n, (int)stride, b);
    FILE *file = fopen(getenv("VIVE_IDCT_CAPTURE_FILE"), "ab");
    if (!file || fwrite(record, sizeof record, 1, file) != 1 || fclose(file))
        abort();
    return true;
}

bool vive_h264_idct_add(uint8_t *p, size_t n, uint8_t *b, size_t m, uint64_t s, uint64_t *w)
{
    return capture(0, p, n, b, m, s, w);
}

bool vive_h264_idct_dc_add(uint8_t *p, size_t n, uint8_t *b, size_t m, uint64_t s, uint64_t *w)
{
    return capture(1, p, n, b, m, s, w);
}

bool vive_h264_idct_block(uint8_t *p, size_t n, uint8_t *b, size_t m, uint64_t s,
                          uint64_t depth, uint64_t side, uint64_t mode, uint64_t *w)
{
    if (depth == 8 && side == 4 && mode >= 3)
        return capture((int)mode, p, n, b, m, s, w);
    return vive_traced_h264_idct_block(p, n, b, m, s, depth, side, mode, w);
}
