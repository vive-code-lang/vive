/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_swscale.h>

/* FFmpeg's filter rows are distinct pointers. Lend just the intersecting
 * samples to the checked dot product without copying or flattening the rows. */
bool ff_vive_sws_visit_tap(uint64_t rows, uint64_t tap, uint64_t first, uint64_t count,
                          uint64_t bytes, uint64_t native_big, uint64_t coeff,
                          uint8_t *accum, size_t capacity)
{
    const void *row;
    memcpy(&row, (const uint8_t *)(uintptr_t)rows + tap * sizeof(row), sizeof(row));
    return vive_sws_add_tap((const uint8_t *)row + first * bytes, count * bytes,
                            accum, capacity, count, bytes, native_big, coeff);
}

static void vive_vertical_single(const void *src, void *dst, int width, int bits,
                                 int big, const uint8_t *dither, int phase)
{
    av_assert0(vive_sws_vertical_single(src, (size_t)width * (bits == 16 ? 4 : 2),
                                        dither, dither ? 8 : 0,
                                        dst, (size_t)width * (bits == 8 ? 1 : 2),
                                        width, bits, big, AV_HAVE_BIGENDIAN, phase));
}

static void vive_vertical_filter(const int16_t *filter, int taps, const void *rows,
                                 void *dst, int width, int bits, int big,
                                 const uint8_t *dither, int phase)
{
    uint32_t accum[64];
    av_assert0(vive_sws_vertical((uintptr_t)rows, (const uint8_t *)filter,
                                 (size_t)taps * sizeof(*filter), dither, dither ? 8 : 0,
                                 dst, (size_t)width * (bits == 8 ? 1 : 2),
                                 (uint8_t *)accum, sizeof(accum), width, bits,
                                 big, AV_HAVE_BIGENDIAN, phase));
}
